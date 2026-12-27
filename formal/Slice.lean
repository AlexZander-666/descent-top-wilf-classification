import MAlgebra

/- Isolate the actual per-j claim in (6) from the sums in L_J.
   The number of bits of a composition of size j is k = j - 1.
   Bits are in reverse order.  skip the head to read the shorter prefix. -/
open P8.M
namespace P8.Slice
def mask (k : Nat) (a : F) : F := fun w => if w.length = k then a w else 0

theorem I_mask (k : Nat) (a : F) : I (mask k a) = mask k (I a) := by
  funext w
  induction w generalizing k a with
  | nil => simp only [I,mask]
  | cons b w ih =>
    cases b
    · rw [I]
      cases k with
      | zero =>
        rw [show sub (Y (mask 0 a)) (X (mask 0 a)) = fun _ => 0 by
             funext w; simp [mask,sub,Y,X],I_zero]; simp [mask]
      | succ k =>
        rw [show sub (Y (mask (k+1) a)) (X (mask (k+1) a)) = mask k (sub (Y a) (X a)) by
            funext w; simp [mask,sub,Y,X]; split <;> simp,ih]
        simp [mask,I]
    · simp [mask,I,X]

theorem J_mask (k : Nat) (a : F) : J (mask k a) = mask k (J a) := by
  funext w
  induction w generalizing k a with
  | nil => simp only [J,mask]
  | cons b w ih =>
    cases k with
    | zero =>
      have e : Y (mask 0 a) = fun _ => 0 := by funext w; simp [Y,mask]
      have d : X (mask 0 a) = fun _ => 0 := by funext w; simp [X,mask]
      have f : H (mask 0 a) = fun _ => 0 := by
        unfold H; rw [e,d,show sub (fun _ => 0) (fun _ => 0) = fun _ => 0 by
          funext; simp [sub],I_zero]
        rfl
      cases b <;> simp [J,f,e,J_const,mask]
    | succ k =>
      have e : Y (mask (k+1) a) = mask k (Y a) := by funext; simp [mask,Y]
      have f : H (mask (k+1) a) = mask k (H a) := by
        unfold H; rw [e, show sub (X (mask (k+1) a)) (mask k (Y a)) =
          mask k (sub (X a) (Y a)) by funext; simp [sub,mask,X,Y]; split <;> simp,I_mask]
        funext; simp only [add,mask]; split <;> simp
      cases b <;> simp only [J,f,e,ih] <;> simp [mask,J]

def cut (bit : Bool) (k : Nat) (a : F) : F
  | [] => 0
  | b :: w => cut bit k a w + (if b = bit then mask k a w else 0)

theorem E (k : Nat) (a : F) : cut false k a = L (mask k a) := by
  funext w; induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [cut,L,ih]

theorem D (k : Nat) (a : F) : cut true k a = K (I (mask k a)) := by
  funext w; induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [cut,K,ih,R_I]

/-- Transpose of D_j J = R⁻¹ J E_j, for all j = k+1. -/
theorem per_j (k : Nat) (a : F) : J (cut true k a) = cut false k (J (I a)) := by
  rw [D,E,← L_J, I_mask, J_mask]
end P8.Slice
