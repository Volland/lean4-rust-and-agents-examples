/-
Chapter 6, "Slicing a real component": the pure core of a
concurrent, disk-backed write buffer. The Rust service wraps the
same `step` in a mutex and performs the returned effects; only the
step function is specified here.
-/
namespace Ch06Slice

abbrev Triple := Nat × Nat × Nat

inductive Cmd where
  | put (t : Triple)
  | flush
  | tick (now : Nat)

inductive Effect where
  | appendWal (t : Triple)
  | writeSegment (ts : List Triple)

structure Buf where
  pending   : List Triple
  lastFlush : Nat
  max       : Nat

/-- One command in, a new state and the effects to perform out. -/
def Buf.step (b : Buf) : Cmd → Buf × List Effect
  | .put t =>
    if b.pending.length + 1 ≥ b.max then
      ({ b with pending := [] },
       [.appendWal t, .writeSegment (b.pending ++ [t])])
    else ({ b with pending := b.pending ++ [t] }, [.appendWal t])
  | .flush => ({ b with pending := [] }, [.writeSegment b.pending])
  | .tick now =>
    if now - b.lastFlush ≥ 1000 then
      ({ b with pending := [], lastFlush := now },
       [.writeSegment b.pending])
    else (b, [])

/-- The triples a list of effects writes to segments. -/
def segs : List Effect → List Triple
  | [] => []
  | .writeSegment ts :: es => ts ++ segs es
  | .appendWal _ :: es => segs es

/-- The triples a command adds. -/
def Cmd.puts : Cmd → List Triple
  | .put t => [t]
  | _ => []

/-- Nothing lost, nothing invented: what was pending plus what came
in is exactly what was written plus what is still pending. -/
theorem step_conserves (b : Buf) (c : Cmd) :
    segs (b.step c).2 ++ (b.step c).1.pending
      = b.pending ++ c.puts := by
  cases c <;> simp only [Buf.step, Cmd.puts] <;>
    (try split) <;> simp [segs]

/-- Durability first: a put is logged before anything else happens. -/
theorem put_logs_first (b : Buf) (t : Triple) :
    (b.step (.put t)).2.head? = some (.appendWal t) := by
  simp only [Buf.step]; split <;> rfl

end Ch06Slice
