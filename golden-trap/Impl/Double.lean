-- Impl/Double.lean (agent-owned)
import Spec
/-- The agent's Lean mirror of its Rust: squares instead of doubling. -/
def doubleImpl (n : Nat) : Nat := n * n
