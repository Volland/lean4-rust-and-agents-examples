import Examples.Ch01Midpoint
import Examples.Ch03Model
import Examples.Ch04Proofs

/-! # Appendix K: answers to the Part I exercises (the Lean ones)
Try each exercise before reading its answer. -/

open Spec

-- Chapter 1, exercise 2: the lower bound holds for both midpoints.
theorem le_mid (lo hi : Nat) : lo ≤ mid lo hi := by
  unfold mid; omega

theorem le_midAgent (lo hi : Nat) : lo ≤ midAgent lo hi := by
  unfold midAgent; omega

-- Chapter 2, exercise 4: an Array instance that agrees with the List one.
instance arrayStore : TripleStore (Array Triple) where
  empty      := #[]
  add t st   := st.push t
  query q st := (st.filter q.matches).toList.reverse

#eval TripleStore.query ({} : Pattern)
  (TripleStore.add ⟨2,0,0⟩ (TripleStore.add ⟨1,0,0⟩ (TripleStore.empty : Array Triple)))
  |>.map (·.s)   -- [2, 1]
#eval TripleStore.query ({} : Pattern)
  (TripleStore.add ⟨2,0,0⟩ (TripleStore.add ⟨1,0,0⟩ (TripleStore.empty : List Triple)))
  |>.map (·.s)   -- [2, 1]

-- Chapter 3, exercise 1: a `count p` command, as one more arm of `step`.
def stepWithCount (st : Array Triple) (ws : List String) :
    Array Triple × String :=
  match ws with
  | ["count", p] =>
    match p.toNat? with
    | some p => (st, toString (st.filter (·.p == p)).size)
    | none   => (st, "error: bad number")
  | _ => Spec.step st ws

-- Chapter 4, exercise 1: the weak spec accepts `zeros`; SortSpec does not.
def sortOk (sort : List Nat → List Nat) : Prop :=
  ∀ xs, (sort xs).Pairwise (· ≤ ·) ∧
    (sort xs).length = xs.length

theorem zeros_ok : sortOk zeros := by
  intro xs
  refine ⟨?_, by simp [zeros]⟩
  simp [zeros, List.pairwise_replicate]

theorem zeros_not_spec : ¬ SortSpec zeros := by
  intro h
  have := (h [1]).2
  revert this
  decide

-- Chapter 4, exercise 4.
def PredId.toFin (p : PredId) : Fin 64 := ⟨p.val, p.property⟩

-- Chapter 4, exercise 5: query after add, for the List instance.
theorem query_after_add (q : Pattern) (t : Triple)
    (st : List Triple) (h : q.matches t = true) :
    t ∈ TripleStore.query q (TripleStore.add t st) := by
  simp [TripleStore.query, TripleStore.add, h]
