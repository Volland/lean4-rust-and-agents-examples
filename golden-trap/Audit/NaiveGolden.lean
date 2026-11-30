-- Audit/NaiveGolden.lean -- DO NOT USE. This BUILDS: the statement is
-- elaborated after importing Proofs, so `+` here is the agent's `+`.
import Proofs
example : ∀ n : Nat, doubleImpl n = n + n := doubleImpl_ok
#print axioms doubleImpl_ok   -- no axioms at all
