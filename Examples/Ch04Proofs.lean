import Examples.Ch02Vocabulary

/-! # Chapter 4: Facts, Then Proofs
Subtypes, a first induction, and the full proof that insertion
sort meets `SortSpec`. -/

open Spec

/-- The contract: the output is ordered and
    is a rearrangement of the input. -/
def SortSpec (sort : List Nat → List Nat) : Prop :=
  ∀ xs, (sort xs).Pairwise (· ≤ ·) ∧ (sort xs).Perm xs

/-- The agent's "sort" that passes a weak spec. -/
def zeros (xs : List Nat) : List Nat := List.replicate xs.length 0

abbrev PredId := { p : Nat // p < 64 }

def PredId.new? (p : Nat) : Option PredId :=
  if h : p < 64 then some ⟨p, h⟩ else none

theorem empty_matches (t : Triple) :
    ({} : Pattern).matches t = true := rfl

example (n : Nat) (h : n < 64) : n + 1 ≤ 64 := by omega

/-- First induction: a filter never grows. -/
theorem filter_length_le (q : Pattern) :
    ∀ st : List Triple,
      (st.filter q.matches).length ≤ st.length := by
  intro st
  induction st with
  | nil => simp
  | cons t ts ih =>
    simp only [List.filter_cons]
    split
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

def ins (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def isort : List Nat → List Nat
  | []      => []
  | x :: xs => ins x (isort xs)

theorem ins_perm (x : Nat) (l : List Nat) :
    (ins x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [ins]
    split
    · exact List.Perm.refl _
    · -- ⊢ (y :: ins x ys).Perm (x :: y :: ys)
      exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem ins_sorted (x : Nat) : ∀ l : List Nat,
    l.Pairwise (· ≤ ·) → (ins x l).Pairwise (· ≤ ·)
  | [], _ => by simp [ins]
  | y :: ys, h => by
    simp only [List.pairwise_cons] at h
    obtain ⟨hy, hys⟩ := h
    simp only [ins]
    split
    · next hxy =>
      simp only [List.pairwise_cons]
      refine ⟨?_, hy, hys⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy (hy z hz)
    · next hxy =>
      simp only [List.pairwise_cons]
      refine ⟨?_, ins_sorted x ys hys⟩
      intro z hz
      have hz' := (ins_perm x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hz'
      · omega
      · exact hy z hz'

theorem isort_perm : ∀ xs : List Nat, (isort xs).Perm xs
  | []      => List.Perm.refl _
  | x :: xs => (ins_perm x (isort xs)).trans
                 ((isort_perm xs).cons x)

theorem isort_sorted : ∀ xs : List Nat,
    (isort xs).Pairwise (· ≤ ·)
  | []      => List.Pairwise.nil
  | x :: xs => ins_sorted x (isort xs) (isort_sorted xs)

theorem isort_correct : SortSpec isort :=
  fun xs => ⟨isort_sorted xs, isort_perm xs⟩

#print axioms isort_correct   -- [propext, Quot.sound]

-- The agent's "tidy" sort from Chapter 7, as a mutant.
def dedupAdj : List Nat → List Nat
  | a :: b :: rest =>
    if a = b then dedupAdj (b :: rest)
    else a :: dedupAdj (b :: rest)
  | l => l

def tidySort (xs : List Nat) : List Nat :=
  dedupAdj (isort xs)

-- The spec must reject the mutant.
example : ¬ SortSpec tidySort := by
  intro h
  have hlen := (h [4, 4]).2.length_eq
  revert hlen
  decide
