-- Audit/Statements.lean (human-owned). Imports Spec and Impl, never
-- Proofs, so every symbol here has its approved meaning.
import Spec
import Impl
namespace Golden
def doubleImpl_ok : Prop := ∀ n : Nat, doubleImpl n = n + n
end Golden
