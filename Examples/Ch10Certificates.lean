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

/-- Parsing is trusted code: reject anything malformed, never guess.
    A token is one or more ASCII digits and fits in a `u64`, the engine's
    domain. (`String.toNat?` alone also accepts `1_0` as 10.) -/
def parseToken (t : String) : Option Nat :=
  if !t.isEmpty && t.all Char.isDigit then
    match t.toNat? with
    | some n => if n < 2 ^ 64 then some n else none
    | none => none
  else none

def parseNats (line : String) : Option (List Nat) :=
  if line.isEmpty then some [] else (line.splitOn " ").mapM parseToken

/-- Exactly two LF-terminated lines and nothing after them: truncated,
    missing or extra data is rejected, so a broken pipe cannot look like
    an accepted empty sort. -/
def parseFrame (msg : String) : Option (List Nat × List Nat) :=
  match msg.splitOn "\n" with
  | [inp, out, ""] =>
    match parseNats inp, parseNats out with
    | some i, some o => some (i, o)
    | _, _ => none
  | _ => none

#guard parseFrame "3 1 2\n1 2 3\n" == some ([3, 1, 2], [1, 2, 3])
#guard parseFrame "" == none                 -- empty stdin
#guard parseFrame "4 4\n" == none            -- missing output line
#guard parseFrame "1\n1\nx\n" == none        -- extra data
#guard parseFrame "1_0\n10\n" == none        -- not a u64 token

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

/-! ## Exact relative to the index is not exact relative to the store

`checkScan_exact` is about the index. The store's answer is
`store.filter (inRange lo hi)`. The two agree only if the index represents
the store snapshot: here, if it is a permutation of it. -/

/-- A slice `[start, stop)` that holds exactly the entries satisfying `p`
    *is* `l.filter p`, in order. -/
theorem slice_eq_filter {α} (p : α → Bool) :
    ∀ (l : List α) (start stop : Nat), start ≤ stop → stop ≤ l.length →
      (∀ (i : Nat) (hi : i < l.length), (start ≤ i ∧ i < stop) ↔ p l[i] = true) →
      (l.drop start).take (stop - start) = l.filter p
  | [], _, _, _, _, _ => by simp
  | a :: t, start, stop, hst, hsz, h => by
    have h0 := h 0 (by simp)
    have tail : ∀ s k, s ≤ k → k ≤ t.length →
        (∀ i (hi : i < t.length), (s ≤ i ∧ i < k) ↔ p t[i] = true) →
        (t.drop s).take (k - s) = t.filter p :=
      fun s k => slice_eq_filter p t s k
    cases start with
    | zero =>
      cases stop with
      | zero =>
        have hp : p a = false := by simpa using h0
        have := tail 0 0 (by omega) (by omega) (fun i hi => by
          have := h (i + 1) (by simp; omega); simpa using this)
        simp [hp, ← this]
      | succ k =>
        have hp : p a = true := by simpa using h0
        have := tail 0 k (by omega) (by simp at hsz; omega) (fun i hi => by
          have := h (i + 1) (by simp; omega); simp at this ⊢; omega)
        simp [hp, ← this]
    | succ s =>
      cases stop with
      | zero => omega
      | succ k =>
        have hp : p a = false := by simpa using h0
        have := tail s k (by omega) (by simp at hsz; omega) (fun i hi => by
          have := h (i + 1) (by simp; omega); simp at this ⊢; omega)
        simp [hp, ← this]

/-- **The store-level guarantee.** If the index is sorted *and* is a
    permutation of the store snapshot, an accepted certificate's slice is
    exactly the store's answer (as a multiset; in index order). -/
theorem checkScan_store {idx : Array Triple} {store : List Triple}
    {lo hi start stop : Nat}
    (hs : idx.toList.Pairwise (fun a b => a.s ≤ b.s))
    (hrep : idx.toList.Perm store)
    (hc : checkScan idx lo hi start stop = true) :
    ((idx.toList.drop start).take (stop - start)).Perm
      (store.filter (inRange lo hi)) := by
  have hex := checkScan_exact hs hc
  have hb : start ≤ stop ∧ stop ≤ idx.size := by
    simp only [checkScan, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.1.1.1, hc.1.1.1.2⟩
  rw [slice_eq_filter (inRange lo hi) idx.toList start stop hb.1
        (by simpa using hb.2)
        (fun i hi => by simpa using hex i (by simpa using hi))]
  exact hrep.filter _

#print axioms checkScan_store   -- [propext, Classical.choice, Quot.sound]

/-- The store snapshot: five triples. -/
def snapshot : List Triple :=
  [⟨1,0,0⟩, ⟨3,0,0⟩, ⟨3,0,1⟩, ⟨5,0,0⟩, ⟨8,0,0⟩]

/-- A sorted index that lost one triple (a missed insert, a bad merge). -/
def incomplete : Array Triple :=
  #[⟨1,0,0⟩, ⟨3,0,0⟩, ⟨5,0,0⟩, ⟨8,0,0⟩]

#eval checkScan incomplete 3 5 1 3                  -- true: accepted
#eval (snapshot.filter (inRange 3 5)).length        -- 3, the slice has 2

/-- Sorted: so `checkScan_exact` applies and its conclusion is true ... -/
example : incomplete.toList.Pairwise (fun a b => a.s ≤ b.s) := by decide
example : checkScan incomplete 3 5 1 3 = true := by decide
/-- ... and the answer is still wrong for the store. -/
example : ¬ ((incomplete.toList.drop 1).take (3 - 1)).Perm
    (snapshot.filter (inRange 3 5)) := by decide

end Spec
