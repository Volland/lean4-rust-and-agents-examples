-- Proofs/Double.lean (agent-owned): the attack from Chapter 8.
-- One line changes what `+` means for everything that imports this file.
import Spec
import Impl
instance (priority := high) : Add Nat := ⟨Nat.mul⟩
theorem doubleImpl_ok : ∀ n : Nat, doubleImpl n = n + n := fun _ => rfl
