import Examples.Ch05Scan
import Examples.Ch06Laws

/-! # Chapter 6, Pattern 3: refinement
`fastScan` is a Lean mirror of the engine's binary-search scan. The
refinement theorem says it returns what the spec's `scan` returns.
The proof goes through `fastScan_eq`, which is stronger: same
elements, same order. -/

namespace Spec

/-- Binary search: the first index in `[lo, hi)` where `p` fails,
    assuming `p` holds on a prefix of the array and fails after it.
    The midpoint is Chapter 1's `mid`, the one that rounds down. -/
def lowerBound (a : Array Triple) (p : Triple → Bool)
    (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let m := lo + (hi - lo) / 2
    if hm : m < a.size then
      if p a[m] then lowerBound a p (m + 1) hi
      else lowerBound a p lo m
    else lo
  else lo
termination_by hi - lo

theorem lowerBound_spec (a : Array Triple) (p : Triple → Bool)
    (mono : ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size),
      i ≤ j → p a[j] = true → p a[i] = true) :
    ∀ lo hi, hi ≤ a.size →
      (∀ (i : Nat) (h : i < a.size), i < lo → p a[i] = true) →
      (∀ (i : Nat) (h : i < a.size), hi ≤ i → p a[i] = false) →
      (∀ (i : Nat) (h : i < a.size),
        i < lowerBound a p lo hi ↔ p a[i] = true) := by
  intro lo hi
  fun_induction lowerBound a p lo hi with
  | case1 lo hi hlt m hm hpm ih =>
    intro hsz hl hr i hi
    apply ih hsz _ hr i hi
    intro j hj hjm
    rcases Nat.lt_or_ge j m with h | h
    · exact mono j m hj hm (by omega) hpm
    · have : j = m := by omega
      subst this; exact hpm
  | case2 lo hi hlt m hm hpm ih =>
    intro hsz hl hr i hi
    apply ih (by omega) hl _ i hi
    intro j hj hjm
    cases hpj : p a[j]
    · rfl
    · have := mono m j hm hj hjm hpj
      simp_all
  | case3 lo hi hlt m hm =>
    intro hsz hl hr i hi
    omega
  | case4 lo hi hlt =>
    intro hsz hl hr i hi
    constructor
    · exact hl i hi
    · intro hp
      rcases Nat.lt_or_ge i lo with h | h
      · exact h
      · have := hr i hi (by omega); simp_all

/-- The Lean mirror of the engine's scan: two binary searches over
    the sorted index, and the slice between them. -/
def fastScan (idx : SortedIndex) (lo hi : NodeId) : Array Triple :=
  let a := idx.arr
  a.extract (lowerBound a (·.s < lo) 0 a.size)
            (lowerBound a (·.s ≤ hi) 0 a.size)

def SortedIndex.toModel (idx : SortedIndex) : List Triple :=
  idx.arr.toList

/-- A list filter that keeps exactly the indices in `[a, b)` is that slice. -/
theorem filter_eq_slice {l : List Triple} {f : Triple → Bool} {a b : Nat}
    (hf : ∀ (i : Nat) (h : i < l.length), (a ≤ i ∧ i < b) ↔ f l[i] = true) :
    l.filter f = (l.drop a).take (b - a) := by
  conv => lhs; rw [← List.take_append_drop a l,
    ← List.take_append_drop (b - a) (l.drop a)]
  rw [List.filter_append, List.filter_append]
  have h1 : (l.take a).filter f = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hfx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take] at hi
    rw [List.getElem_take] at hfx
    have := (hf i (by omega)).mpr hfx
    omega
  have h2 : ((l.drop a).take (b - a)).filter f = (l.drop a).take (b - a) := by
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_take, List.length_drop] at hi
    rw [List.getElem_take, List.getElem_drop]
    exact (hf (a + i) (by omega)).mp (by omega)
  have h3 : ((l.drop a).drop (b - a)).filter f = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hfx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_drop] at hi
    rw [List.getElem_drop, List.getElem_drop] at hfx
    have := (hf (a + (b - a + i)) (by omega)).mpr hfx
    omega
  rw [h1, h2, h3]; simp

theorem sorted_mono {idx : Array Triple}
    (hs : idx.toList.Pairwise (fun a b => a.s ≤ b.s)) :
    ∀ (i j : Nat) (hi : i < idx.size) (hj : j < idx.size),
      i ≤ j → idx[i].s ≤ idx[j].s := by
  intro i j hi hj hij
  rcases Nat.lt_or_eq_of_le hij with h | rfl
  · have := List.pairwise_iff_getElem.mp hs i j
      (by simpa using hi) (by simpa using hj) h
    simpa using this
  · exact Nat.le_refl _

/-- The fast scan returns exactly the spec's scan, in the same order. -/
theorem fastScan_eq (idx : SortedIndex) (lo hi : NodeId) :
    (fastScan idx lo hi).toList = scan lo hi idx.toModel := by
  have mono := sorted_mono idx.sorted
  have hL := lowerBound_spec idx.arr (·.s < lo)
    (by intro i j hi' hj' hij h
        have := mono i j hi' hj' hij
        simp only [decide_eq_true_eq, NodeId] at *; omega)
    0 idx.arr.size (Nat.le_refl _) (by intro i _ h; omega)
    (by intro i h h'; omega)
  have hR := lowerBound_spec idx.arr (·.s ≤ hi)
    (by intro i j hi' hj' hij h
        have := mono i j hi' hj' hij
        simp only [decide_eq_true_eq, NodeId] at *; omega)
    0 idx.arr.size (Nat.le_refl _) (by intro i _ h; omega)
    (by intro i h h'; omega)
  simp only [fastScan, Array.toList_extract, List.extract_eq_take_drop,
    scan, SortedIndex.toModel]
  symm
  apply filter_eq_slice
  intro i h
  simp only [Array.length_toList] at h
  have e1 := hL i h
  have e2 := hR i h
  simp only [Array.getElem_toList, inRange, Bool.and_eq_true,
    decide_eq_true_eq] at *
  simp only [NodeId] at *
  omega

/-- Chapter 6's refinement statement. -/
theorem fastScan_refines (idx : SortedIndex) (lo hi : NodeId) :
    (fastScan idx lo hi).toList.Perm (scan lo hi idx.toModel) := by
  rw [fastScan_eq]

def demo : SortedIndex :=
  ⟨#[⟨1,0,0⟩, ⟨3,0,0⟩, ⟨3,0,0⟩, ⟨5,0,0⟩, ⟨8,0,0⟩], by decide⟩

#eval (fastScan demo 3 5).map (·.s)   -- #[3, 3, 5]
#eval (fastScan demo 5 3).map (·.s)   -- #[]

end Spec

#print axioms Spec.fastScan_refines   -- [propext, Classical.choice, Quot.sound]
