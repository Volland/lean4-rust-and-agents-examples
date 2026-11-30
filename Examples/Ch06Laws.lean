import Examples.Ch02Vocabulary

/-! # Chapter 6: Writing Specs in Lean
Invariants as fields, and laws as a lawful class. -/

namespace Spec

/-- A sorted index: the array carries the proof that it is sorted. -/
structure SortedIndex where
  arr    : Array Triple
  sorted : arr.toList.Pairwise (fun a b => a.s ≤ b.s)

open TripleStore in
/-- What every store must do, whatever its representation. -/
class LawfulStore (σ : Type) [TripleStore σ] : Prop where
  query_empty :
    ∀ q, query q (empty : σ) = []
  add_found :
    ∀ (st : σ) t q, q.matches t = true →
      t ∈ query q (add t st)
  add_other :
    ∀ (st : σ) t q, q.matches t = false →
      query q (add t st) = query q st

instance : LawfulStore (List Triple) where
  query_empty := fun _ => rfl
  add_found := by
    intro st t q h
    simp [TripleStore.query, TripleStore.add, h]
  add_other := by
    intro st t q h
    simp [TripleStore.query, TripleStore.add, h]

end Spec
