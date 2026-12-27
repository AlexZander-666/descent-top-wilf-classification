import Scope
import Slice

namespace P8
def Scope.BursteinTarget : Prop :=
  ∀ p q : Word, IsPerm 4 p → IsPerm 4 q → (Scope.Wilf p q ↔ Together p q)

def Scope.PreserveTarget : Prop :=
  ∀ n : Nat, ∃ f : Scope.Av n [2,3,1,4] ≃ Scope.Av n [3,1,2,4],
    ∀ w, T (f w).val = T w.val ∧ U (f w).val = U w.val ∧
      (f w).val.getLast? = w.val.getLast?

def Slice.PerTarget : Prop :=
  ∀ (k : Nat) (a : M.F), M.J (Slice.cut true k a) = Slice.cut false k (M.J (M.I a))

theorem wilf : Scope.BursteinTarget := fun _ _ => Scope.burstein11
theorem simultaneous : Scope.PreserveTarget := Scope.preserveTogether
theorem transpose_slice : Slice.PerTarget := Slice.per_j
end P8
