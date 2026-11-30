import Examples.Ch03Model
import Examples.Ch06Refinement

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

/-- An `Option.any` test on `a[k]?` passed, so `k` is in bounds. -/
theorem any_getElem? {a : Array Triple} {k : Nat} {p : Triple → Bool}
    (h : a[k]?.any p = true) : ∃ hk : k < a.size, p a[k] = true := by
  rcases (Option.any_eq_true _ _).mp h with ⟨y, hy, hp⟩
  by_cases hk : k < a.size
  · rw [Array.getElem?_eq_getElem hk] at hy
    cases hy
    exact ⟨hk, hp⟩
  · simp [hk] at hy

-- sorted_mono: Chapter 6 (Examples/Ch06Refinement.lean)

/-- `checkScan` is sound on a sorted index: when it accepts, the
    slice `[start, stop)` is exactly the set of in-range entries.
    (`NodeId` is an `abbrev` for `Nat`, and `omega` only sees facts
    stated over `Nat`, hence `simp only [NodeId]` before each `omega`.) -/
theorem checkScan_exact {idx : Array Triple}
    {lo hi start stop : Nat}
    (hs : idx.toList.Pairwise (fun a b => a.s ≤ b.s))
    (hc : checkScan idx lo hi start stop = true) :
    ∀ (i : Nat) (h : i < idx.size),
      (start ≤ i ∧ i < stop) ↔ inRange lo hi idx[i] = true := by
  intro i hi'
  have mono := sorted_mono hs
  simp only [checkScan, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hs1, hs2⟩
    rcases h5 with h5 | ⟨ha, hb⟩
    · omega
    obtain ⟨hk1, ha⟩ := any_getElem? ha
    obtain ⟨hk2, hb⟩ := any_getElem? hb
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    have := mono start i hk1 hi' hs1
    have hle : i ≤ stop - 1 := by omega
    have h6 := mono i (stop - 1) hi' hk2 hle
    simp only [NodeId] at *
    omega
  · rintro ⟨hl, hh⟩
    constructor
    · rcases Nat.lt_or_ge i start with hlt | hge
      · rcases h3 with h3 | h3
        · omega
        obtain ⟨hk, hp⟩ := any_getElem? h3
        simp only [decide_eq_true_eq] at hp
        have := mono i (start - 1) hi' hk (by omega)
        simp only [NodeId] at *
        omega
      · exact hge
    · rcases Nat.lt_or_ge i stop with hlt | hge
      · exact hlt
      · rcases h4 with h4 | h4
        · omega
        obtain ⟨hk, hp⟩ := any_getElem? h4
        simp only [decide_eq_true_eq] at hp
        have := mono stop i hk hi' hge
        simp only [NodeId] at *
        omega

#print axioms checkScan_exact   -- [propext, Classical.choice, Quot.sound]

/-- With the invariant carried by the type, the hypothesis disappears. -/
theorem checkScan_exact' (idx : SortedIndex)
    {lo hi start stop : Nat}
    (hc : checkScan idx.arr lo hi start stop = true) :
    ∀ (i : Nat) (h : i < idx.arr.size),
      (start ≤ i ∧ i < stop) ↔
        inRange lo hi idx.arr[i] = true :=
  checkScan_exact idx.sorted hc

end Spec
