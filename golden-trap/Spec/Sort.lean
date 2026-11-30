namespace Spec
def ins (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys
def isort : List Nat → List Nat
  | []      => []
  | x :: xs => ins x (isort xs)
def SortSpec (sort : List Nat → List Nat) : Prop :=
  ∀ xs, (sort xs).Pairwise (· ≤ ·) ∧ (sort xs).Perm xs
def addZero (n : Nat) : Nat := n + 0
end Spec
