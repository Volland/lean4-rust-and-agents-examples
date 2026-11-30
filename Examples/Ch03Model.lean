import Examples.Ch02Vocabulary

/-! # Chapter 3: Rosetta II — Effects, Mutation and the Executable Model
The pure core of the reference model. The effects shell is
`Examples/Ch03Main.lean`, built as the `store-model` executable. -/

open Spec

def sumSquares (xs : Array Nat) : Nat := Id.run do
  let mut total := 0
  for x in xs do
    total := total + x * x
  return total

#eval sumSquares #[1, 2, 3]   -- 14

def bump (xs : Array Nat) : Array Nat := Id.run do
  let mut ys := xs
  for i in [0:ys.size] do
    ys := ys.modify i (· + 1)
  return ys

#eval bump #[1, 2, 3]         -- #[2, 3, 4]

namespace Spec

def render (ts : Array Triple) : String :=
  " ".intercalate (ts.toList.map fun t =>
    s!"{t.s}:{t.p}:{t.o}")

def step (st : Array Triple) :
    List String → Array Triple × String
  | ["add", s, p, o] =>
    match s.toNat?, p.toNat?, o.toNat? with
    | some s, some p, some o => (st.push ⟨s, p, o⟩, "ok")
    | _, _, _ => (st, "error: bad number")
  | ["scan", lo, hi] =>
    match lo.toNat?, hi.toNat? with
    | some lo, some hi =>
      if lo > hi then (st, "error: empty range")
      else (st, render (st.filter (inRange lo hi)))
    | _, _ => (st, "error: bad number")
  | _ => (st, "error: unknown command")

end Spec

/-- Split a protocol line into words. Lean 4.36 renamed
    `String.trim` to `trimAscii`, which returns a `String.Slice`,
    hence the `.toString`. -/
def words (line : String) : List String :=
  (line.splitOn " ").map (·.trimAscii.toString)
    |>.filter (· ≠ "")

-- The protocol table from the chapter, as checked examples.
#guard (Spec.step #[] (words "add 5 7 1")).2 == "ok"
#guard (Spec.step #[] (words "scan 5 1")).2 == "error: empty range"
#guard (Spec.step #[] (words "add x 1 2")).2 == "error: bad number"
