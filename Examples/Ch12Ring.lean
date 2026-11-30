/-!
# Chapter 12: an Aeneas-style model of `store/src/ring.rs`, with proofs

Written by hand in the shape Aeneas produces, and self-contained: the
small `Result` monad, the bounded integers and `Vec` below stand in for
the Aeneas standard library. Real Charon + Aeneas output differs in
names and details (for example `Std.Usize`, `alloc.vec.Vec.update`,
and the `progress` tactic). The theorems are complete: no `sorry`.
-/

namespace Ch12

/-! ## The runtime: `Result`, machine integers, `Vec` -/

inductive Error where
  | overflow | divByZero | outOfBounds
  deriving Repr, DecidableEq

/-- Every Rust operation that can panic returns a `Result`. -/
inductive Result (α : Type) where
  | ok : α → Result α
  | fail : Error → Result α
  deriving Repr, DecidableEq

open Result

def Result.bind {α β} (x : Result α) (f : α → Result β) : Result β :=
  match x with
  | ok a => f a
  | fail e => fail e

instance : Monad Result where
  pure := ok
  bind := Result.bind

@[simp] theorem bind_ok {α β} (a : α) (f : α → Result β) :
    (Result.ok a >>= f : Result β) = f a := rfl

def Usize.max : Nat := 2 ^ 64 - 1

@[ext] structure Usize where
  val : Nat
  hmax : val ≤ Usize.max
  deriving DecidableEq

@[ext] structure U64 where
  val : Nat
  hmax : val ≤ Usize.max
  deriving DecidableEq

instance : Repr Usize := ⟨fun n _ => repr n.val⟩
instance : Repr U64 := ⟨fun n _ => repr n.val⟩
instance : Inhabited U64 := ⟨⟨0, by decide⟩⟩

/-- `n#usize` is a literal; the bound is checked when the file builds. -/
macro:max n:num "#usize" : term => `(Usize.mk $n (by decide))
macro:max n:num "#u64" : term => `(U64.mk $n (by decide))

/-- Checked `+`: Rust panics on overflow. -/
def Usize.add (a b : Usize) : Result Usize :=
  if h : a.val + b.val ≤ Usize.max then ok ⟨a.val + b.val, h⟩
  else fail .overflow

/-- Checked `-`: Rust panics on underflow. -/
def Usize.sub (a b : Usize) : Result Usize :=
  if b.val ≤ a.val then ok ⟨a.val - b.val, Nat.le_trans (Nat.sub_le _ _) a.hmax⟩
  else fail .overflow

/-- Checked `%`: Rust panics on division by zero. -/
def Usize.rem (a b : Usize) : Result Usize :=
  if b.val = 0 then fail .divByZero
  else ok ⟨a.val % b.val, Nat.le_trans (Nat.mod_le _ _) a.hmax⟩

/-- `&` cannot fail. -/
def Usize.and (a b : Usize) : Usize :=
  ⟨a.val &&& b.val, Nat.le_trans Nat.and_le_right b.hmax⟩

-- As in Aeneas, `a + b` on machine integers is a `Result`, used with `←`.
instance : HAdd Usize Usize (Result Usize) := ⟨Usize.add⟩
instance : HSub Usize Usize (Result Usize) := ⟨Usize.sub⟩
instance : HMod Usize Usize (Result Usize) := ⟨Usize.rem⟩

theorem Usize.add_ok {a b : Usize} (h : a.val + b.val ≤ Usize.max) :
    a + b = ok ⟨a.val + b.val, h⟩ := by
  show Usize.add a b = _; simp [Usize.add, h]

theorem Usize.sub_ok {a b : Usize} (h : b.val ≤ a.val) :
    a - b = ok ⟨a.val - b.val, Nat.le_trans (Nat.sub_le _ _) a.hmax⟩ := by
  show Usize.sub a b = _; simp [Usize.sub, h]

theorem Usize.rem_ok {a b : Usize} (h : b.val ≠ 0) :
    a % b = ok ⟨a.val % b.val, Nat.le_trans (Nat.mod_le _ _) a.hmax⟩ := by
  show Usize.rem a b = _; simp [Usize.rem, h]

/-- `Vec<u64>`: a list whose length fits in a `usize`. -/
structure Vec where
  val : List U64
  hlen : val.length ≤ Usize.max

def Vec.len (v : Vec) : Usize := ⟨v.val.length, v.hlen⟩

/-- `v[i]`: panics when out of bounds. -/
def Vec.index (v : Vec) (i : Usize) : Result U64 :=
  if h : i.val < v.val.length then ok v.val[i.val] else fail .outOfBounds

/-- `v[i] = x`: panics when out of bounds. -/
def Vec.update (v : Vec) (i : Usize) (x : U64) : Result Vec :=
  if i.val < v.val.length then
    ok ⟨v.val.set i.val x, by simpa using v.hlen⟩
  else fail .outOfBounds

theorem Vec.index_ok {v : Vec} {i : Usize} (h : i.val < v.val.length) :
    v.index i = ok v.val[i.val] := by
  simp [Vec.index, h]

theorem Vec.update_ok {v : Vec} {i : Usize} {x : U64} (h : i.val < v.val.length) :
    v.update i x = ok ⟨v.val.set i.val x, by simpa using v.hlen⟩ := by
  simp [Vec.update, h]

/-! ## The translated code -/

structure Ring where
  buf : Vec
  head : Usize
  len : Usize

def Ring.push (self : Ring) (x : U64) : Result (Bool × Ring) := do
  let cap := Vec.len self.buf
  if self.len = cap then ok (false, self)
  else
    let i ← self.head + self.len          -- may fail: overflow
    let tail ← i % cap                    -- may fail: cap = 0
    let buf ← Vec.update self.buf tail x  -- may fail: bounds
    let len ← self.len + 1#usize          -- may fail: overflow
    ok (true, { self with buf, len })

def Ring.pop (self : Ring) : Result (Option U64 × Ring) := do
  if self.len = 0#usize then ok (none, self)
  else
    let x ← Vec.index self.buf self.head
    let h1 ← self.head + 1#usize
    let head ← h1 % Vec.len self.buf
    let len ← self.len - 1#usize
    ok (some x, { self with head, len })

/-- The agent's "faster" pop: `& (cap - 1)` instead of `% cap`. -/
def Ring.pop_masked (self : Ring) : Result (Option U64 × Ring) := do
  if self.len = 0#usize then ok (none, self)
  else
    let x ← Vec.index self.buf self.head
    let h1 ← self.head + 1#usize
    let m ← Vec.len self.buf - 1#usize
    let head := Usize.and h1 m
    let len ← self.len - 1#usize
    ok (some x, { self with head, len })

/-! ## The spec -/

def Ring.cap (r : Ring) : Nat := r.buf.val.length

/-- Slots in use, oldest first. -/
def Ring.contents (r : Ring) : List U64 :=
  (List.range r.len.val).map fun i =>
    r.buf.val[(r.head.val + i) % r.cap]!

structure Ring.Inv (r : Ring) : Prop where
  cap_pos : 0 < r.cap
  head_lt : r.head.val < r.cap
  len_le  : r.len.val ≤ r.cap
  no_ovf  : 2 * r.cap ≤ Usize.max

/-! ## Proofs -/

/-- Below `2 * c`, `% c` subtracts `c` at most once. -/
theorem mod_of_lt_two_mul {n c : Nat} (h : n < 2 * c) :
    n % c = if n < c then n else n - c := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Distinct offsets below `cap` land in distinct slots. -/
theorem slot_ne {h i j c : Nat} (hh : h < c) (hi : i < c) (hj : j < c)
    (hij : i ≠ j) : (h + i) % c ≠ (h + j) % c := by
  rw [mod_of_lt_two_mul (n := h + i) (by omega),
      mod_of_lt_two_mul (n := h + j) (by omega)]
  split <;> split <;> omega

theorem push_full (r : Ring) (x : U64)
    (hfull : r.len.val = r.cap) :
    r.push x = ok (false, r) := by
  have : r.len = Vec.len r.buf := Usize.ext hfull
  simp [Ring.push, this]

theorem push_spec (r : Ring) (x : U64) (h : r.Inv)
    (hfree : r.len.val < r.cap) :
    ∃ r', r.push x = ok (true, r') ∧ r'.Inv ∧
      r'.contents = r.contents ++ [x] := by
  obtain ⟨cap_pos, head_lt, len_le, no_ovf⟩ := h
  simp only [Ring.cap] at *
  have hne : r.len ≠ Vec.len r.buf := fun e => by
    have : r.len.val = r.buf.val.length := congrArg Usize.val e
    omega
  have hadd : r.head.val + r.len.val ≤ Usize.max := by omega
  have hcap : (Vec.len r.buf).val ≠ 0 := by show r.buf.val.length ≠ 0; omega
  have htail : (r.head.val + r.len.val) % r.buf.val.length < r.buf.val.length :=
    Nat.mod_lt _ cap_pos
  have hlen : r.len.val + 1 ≤ Usize.max := by omega
  refine ⟨{ r with
      buf := ⟨r.buf.val.set ((r.head.val + r.len.val) % r.buf.val.length) x,
        by simpa using r.buf.hlen⟩,
      len := ⟨r.len.val + 1, hlen⟩ }, ?_, ?_, ?_⟩
  · simp only [Ring.push, hne, ↓reduceIte]       -- not full
    rw [Usize.add_ok hadd, bind_ok,              -- head + len fits
        Usize.rem_ok hcap, bind_ok]              -- cap ≠ 0
    rw [Vec.update_ok, bind_ok,                  -- tail < cap
        Usize.add_ok hlen, bind_ok]              -- len + 1 fits
    · rfl
    · exact htail
  · exact ⟨by simp [Ring.cap]; omega, by simp [Ring.cap]; omega,
      by simp [Ring.cap]; omega, by simp [Ring.cap]; omega⟩
  · simp only [Ring.contents, Ring.cap, List.length_set]
    rw [List.range_succ, List.map_append]
    congr 1
    · apply List.map_congr_left
      intro i hi
      simp only [List.mem_range] at hi
      have hslot := slot_ne (c := r.buf.val.length) head_lt
        (by omega : i < r.buf.val.length) hfree (by omega : i ≠ r.len.val)
      simp [List.getElem?_set_ne hslot.symm]
    · simp [htail]

theorem pop_spec (r : Ring) (h : r.Inv)
    (hne : 0 < r.len.val) :
    ∃ r', r.pop = ok (some (r.contents.head!), r') ∧
      r'.Inv ∧ r'.contents = r.contents.tail := by
  obtain ⟨cap_pos, head_lt, len_le, no_ovf⟩ := h
  simp only [Ring.cap] at *
  have hz : r.len ≠ 0#usize := fun e => by
    have : r.len.val = 0 := congrArg Usize.val e
    omega
  have hadd : r.head.val + 1 ≤ Usize.max := by omega
  have hcap : (Vec.len r.buf).val ≠ 0 := by show r.buf.val.length ≠ 0; omega
  have hsub : (1#usize).val ≤ r.len.val := hne
  obtain ⟨n, hn⟩ : ∃ n, r.len.val = n + 1 := ⟨r.len.val - 1, by omega⟩
  have hhead : r.contents.head! = r.buf.val[r.head.val] := by
    simp only [Ring.contents, Ring.cap, hn, List.range_succ_eq_map,
      List.map_cons, List.head!, Nat.add_zero, Nat.mod_eq_of_lt head_lt]
    exact getElem!_pos r.buf.val r.head.val head_lt
  refine ⟨{ r with
      head := ⟨(r.head.val + 1) % r.buf.val.length,
        Nat.le_trans (Nat.mod_le _ _) hadd⟩,
      len := ⟨r.len.val - 1, Nat.le_trans (Nat.sub_le _ _) r.len.hmax⟩ },
    ?_, ?_, ?_⟩
  · simp only [Ring.pop, hz, ↓reduceIte]
    rw [Vec.index_ok head_lt, bind_ok, Usize.add_ok hadd, bind_ok,
      Usize.rem_ok hcap, bind_ok, Usize.sub_ok hsub, bind_ok, hhead]
    rfl
  · exact ⟨by simp [Ring.cap]; omega,
      by simp only [Ring.cap]; exact Nat.mod_lt _ cap_pos,
      by simp [Ring.cap]; omega, by simp [Ring.cap]; omega⟩
  · simp only [Ring.contents, Ring.cap, hn, List.range_succ_eq_map,
      List.map_cons, List.map_map, List.tail_cons, Nat.add_sub_cancel]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.mod_add_mod, Nat.succ_eq_add_one, Nat.add_assoc,
      Nat.add_comm 1 i]

/-! ## The bit mask breaks FIFO at capacity 3 -/

/-- A full ring of capacity 3 holding `1, 2, 3`. -/
def full3 : Ring :=
  { buf := ⟨[1#u64, 2#u64, 3#u64], by decide⟩, head := 0#usize, len := 3#usize }

theorem full3_inv : full3.Inv :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Pop twice and return both values. -/
def popTwice (pop : Ring → Result (Option U64 × Ring)) :
    Result (Option U64 × Option U64) := do
  let (a, r) ← pop full3
  let (b, _) ← pop r
  ok (a, b)

#eval popTwice Ring.pop         -- ok (some 1, some 2)
#eval popTwice Ring.pop_masked  -- ok (some 1, some 1): FIFO broken

example : popTwice Ring.pop_masked = ok (some 1#u64, some 1#u64) := by decide

/-- `pop_spec` is false for `pop_masked`: at capacity 3 it does not remove
the oldest element. So no proof of it exists. -/
theorem pop_masked_not_fifo :
    ¬ ∀ r : Ring, r.Inv → 0 < r.len.val →
      ∃ r', r.pop_masked = ok (some (r.contents.head!), r') ∧
        r'.Inv ∧ r'.contents = r.contents.tail := by
  intro hspec
  obtain ⟨r', h1, _, h3⟩ := hspec full3 full3_inv (by decide)
  have : full3.pop_masked =
      ok (some 1#u64, { full3 with head := 0#usize, len := 2#usize }) := rfl
  rw [this] at h1
  cases h1
  revert h3; decide

#print axioms push_spec
#print axioms push_full
#print axioms pop_spec

end Ch12
