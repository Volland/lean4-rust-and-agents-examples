import Examples.Ch02Vocabulary

/-! # Chapter 5: Specs Are the New Source Code
The range-scan spec: examples a reviewer can read, and the two
theorems that pin the scan down. -/

namespace Spec

-- inRange (Chapter 2): closed range, both ends included.
def scan (lo hi : NodeId) (st : List Triple) : List Triple :=
  st.filter (inRange lo hi)

def t1 : Triple := { s := 1, p := 7, o := 2 }
def t5 : Triple := { s := 5, p := 7, o := 1 }

example : scan 1 5 [t1, t5] = [t1, t5] := by decide
example : scan 2 5 [t1, t5] = [t5]     := by decide
example : scan 5 5 [t1, t5] = [t5]     := by decide

/-- Nothing outside the range comes back. -/
theorem scan_sound (lo hi : NodeId) (st : List Triple) :
    ∀ t ∈ scan lo hi st, lo ≤ t.s ∧ t.s ≤ hi := by
  intro t ht
  simp only [scan, List.mem_filter, inRange,
    Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ht.2

/-- Everything inside the range comes back. -/
theorem scan_complete (lo hi : NodeId)
    (st : List Triple) :
    ∀ t ∈ st, lo ≤ t.s → t.s ≤ hi →
      t ∈ scan lo hi st := by
  intro t ht h1 h2
  simp [scan, inRange, List.mem_filter, ht, h1, h2]

/-- The mutant that drops the upper bound (Chapters 10 and 11). -/
def scanMutant (lo hi : NodeId) (st : List Triple) : List Triple :=
  st.filter (fun t => lo ≤ t.s && t.s < hi)

-- The third example rejects it.
example : scanMutant 5 5 [t1, t5] ≠ [t5] := by decide

end Spec
