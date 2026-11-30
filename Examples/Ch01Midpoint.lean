/-! # Chapter 1: Why Lean, for Rust People
The five-minute payoff: a progress property of a binary-search midpoint. -/

def mid (lo hi : Nat) : Nat := lo + (hi - lo) / 2
def midAgent (lo hi : Nat) : Nat := lo + (hi - lo + 1) / 2

#eval mid 0 1        -- 0
#eval midAgent 0 1   -- 1   (the upper bound itself)

theorem mid_lt (lo hi : Nat) (h : lo < hi) :
    mid lo hi < hi := by
  unfold mid
  omega

/- The same theorem for the agent's version does not prove:

theorem midAgent_lt (lo hi : Nat) (h : lo < hi) :
    midAgent lo hi < hi := by
  unfold midAgent
  omega   -- fails: a counterexample has hi - lo = 1

Uncomment it to see omega's error. What does hold is its negation: -/
theorem midAgent_not_lt :
    ¬ ∀ lo hi : Nat, lo < hi → midAgent lo hi < hi := by
  intro h
  have := h 0 1 (by decide)
  revert this
  decide

example : midAgent 0 1 = 1 := by decide
example : midAgent 0 1 = 1 := rfl
