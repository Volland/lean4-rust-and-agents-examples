import Examples.Ch03Model
import Examples.Ch06Laws

/-! # Chapter 10: Untrusted Oracle, Trusted Checker
Small checkers that decide whether to believe an answer, and the
soundness theorems that make them worth trusting. The executable
sort-certificate gate is `Examples/Ch10Main.lean` (`check-sort`). -/

namespace Spec

def checkSortedOnly (_inp out : List Nat) : Bool :=
  decide (out.Pairwise (· ≤ ·))

#eval checkSortedOnly [4, 4] [4]   -- true: the weak checker is fooled

/-- Accept `out` as a sort of `inp` only if it meets SortSpec. -/
def checkSort (inp out : List Nat) : Bool :=
  decide (out.Pairwise (· ≤ ·)) && decide (out.Perm inp)

#eval checkSort [4, 4] [4]            -- false: caught
#eval checkSort [3, 1, 2] [1, 2, 3]   -- true

theorem checkSort_sound {inp out : List Nat}
    (h : checkSort inp out = true) :
    out.Pairwise (· ≤ ·) ∧ out.Perm inp := by
  simpa [checkSort] using h

-- words: Chapter 3's tokenizer
def parseNats (line : String) : Option (List Nat) :=
  (words line).mapM String.toNat?

/-- Certificate for a range scan over a sorted index:
    the answer is the slice `[start, stop)`. -/
def checkScan (idx : Array Triple)
    (lo hi start stop : Nat) : Bool :=
  start ≤ stop && stop ≤ idx.size
  && (start == 0 || idx[start - 1]?.any (·.s < lo))
  && (stop == idx.size || idx[stop]?.any (hi < ·.s))
  && (start == stop
      || ((idx[start]?.any (inRange lo hi))
          && (idx[stop - 1]?.any (inRange lo hi))))

def ix : Array Triple :=
  #[⟨1,0,0⟩, ⟨3,0,0⟩, ⟨3,0,0⟩, ⟨5,0,0⟩, ⟨8,0,0⟩]

#eval checkScan ix 3 5 1 4   -- true
#eval checkScan ix 3 5 1 3   -- false: the upper bound was dropped

/-- The soundness statement for `checkScan`.
    OPEN: not yet proved. The book's trust ledger lists it, and
    `#print axioms checkScan_exact'` reports `sorryAx` until it is. -/
theorem checkScan_exact {idx : Array Triple}
    {lo hi start stop : Nat}
    (hs : idx.toList.Pairwise (fun a b => a.s ≤ b.s))
    (hc : checkScan idx lo hi start stop = true) :
    ∀ (i : Nat) (h : i < idx.size),
      (start ≤ i ∧ i < stop) ↔ inRange lo hi idx[i] = true := by
  sorry

/-- With the invariant carried by the type, the hypothesis disappears. -/
theorem checkScan_exact' (idx : SortedIndex)
    {lo hi start stop : Nat}
    (hc : checkScan idx.arr lo hi start stop = true) :
    ∀ (i : Nat) (h : i < idx.arr.size),
      (start ≤ i ∧ i < stop) ↔
        inRange lo hi idx.arr[i] = true :=
  checkScan_exact idx.sorted hc

end Spec
