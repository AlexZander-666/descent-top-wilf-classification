import Std

/- The transpose of the signed change of basis in §5. A positive composition of
   m has m-1 internal bits, in reverse order. No coefficients are discarded. -/
namespace P8.M

abbrev Bits := List Bool
abbrev F := Bits → Int
def X (a : F) : F := fun w => a (true :: w)
def Y (a : F) : F := fun w => a (false :: w)
def add (a b : F) : F := fun w => a w + b w
def sub (a b : F) : F := fun w => a w - b w

def P (a : F) : F
  | [] => a []
  | true :: w => P (Y a) w + X a w
  | false :: w => P (Y a) w

def R (a : F) : F
  | [] => a []
  | true :: w => X a w
  | false :: w => R (Y a) w + X a w

def I (a : F) : F
  | [] => a []
  | true :: w => X a w
  | false :: w => I (sub (Y a) (X a)) w

def H (a : F) : F := add (Y a) (I (sub (X a) (Y a)))

def J (a : F) : F
  | [] => a []
  | true :: w => J (Y a) w
  | false :: w => J (H a) w

def L (a : F) : F
  | [] => 0
  | true :: w => L a w
  | false :: w => L a w + a w

def K (a : F) : F
  | [] => 0
  | true :: w => K a w + R a w
  | false :: w => K a w

theorem R_add (a b : F) : R (add a b) = add (R a) (R b) := by
  funext w
  induction w generalizing a b with
  | nil => rfl
  | cons h w ih =>
    cases h
    · rw [R, show Y (add a b) = add (Y a) (Y b) from rfl, ih]
      simp only [add, X, R]
      omega
    · rfl

theorem I_add (a b : F) : I (add a b) = add (I a) (I b) := by
  funext w
  induction w generalizing a b with
  | nil => rfl
  | cons h w ih =>
    cases h
    · rw [I, show sub (Y (add a b)) (X (add a b)) = add (sub (Y a) (X a)) (sub (Y b) (X b))
          by funext t; simp only [add, sub, Y, X]; omega, ih]
      rfl
    · rfl

theorem I_zero : I (fun _ => 0) = fun _ => 0 := by
  funext w
  have h := congrFun (I_add (fun _ => 0) (fun _ => 0)) w
  change I (fun _ => 0) w = I (fun _ => 0) w + I (fun _ => 0) w at h
  omega

theorem R_I (a : F) : R (I a) = a := by
  funext w
  induction w generalizing a with
  | nil => rfl
  | cons h w ih =>
    cases h
    · rw [R, show Y (I a) = I (sub (Y a) (X a)) by funext; rfl, ih]
      change a (false :: w) - a (true :: w) + a (true :: w) = _
      omega
    · rfl

theorem I_R (a : F) : I (R a) = a := by
  funext w
  induction w generalizing a with
  | nil => rfl
  | cons h w ih =>
    cases h
    · rw [I, show sub (Y (R a)) (X (R a)) = R (Y a) by
            funext v; change R (Y a) v + X a v - X a v = _; omega, ih]
      rfl
    · rfl

theorem H_add (a b : F) : H (add a b) = add (H a) (H b) := by
  unfold H
  rw [show sub (X (add a b)) (Y (add a b)) = add (sub (X a) (Y a)) (sub (X b) (Y b))
      by funext t; simp only [add, sub, Y, X]; omega, I_add]
  funext w
  simp only [add, Y]
  omega

theorem J_add (a b : F) : J (add a b) = add (J a) (J b) := by
  funext w
  induction w generalizing a b with
  | nil => rfl
  | cons h w ih =>
    cases h
    · rw [J, H_add, ih]; rfl
    · exact ih (Y a) (Y b)

theorem J_const (i : Int) : J (fun _ => i) = fun _ => i := by
  funext w
  induction w with
  | nil => rfl
  | cons h w ih =>
    cases h
    · rw [J, show H (fun _ => i) = (fun _ => i) by
             unfold H
             rw [show sub (X (fun _ => i)) (Y (fun _ => i)) = (fun _ => 0) by
                   funext; simp [X,Y,sub], I_zero]
             funext; simp [add,Y]]
      exact ih
    · exact ih

theorem H_R (a : F) : H (R a) = sub (Y (R a)) (Y a) := by
  unfold H
  rw [show sub (X (R a)) (Y (R a)) = R (fun t => -(Y a t)) by
        have h : R (fun t => -(Y a t)) = (fun t => -R (Y a) t) := by
          funext t
          have e := congrFun (R_add (Y a) (fun t => -Y a t)) t
          rw [show add (Y a) (fun t => -Y a t) = (fun _ => 0) by
                funext; simp [add]; omega,
              show R (fun _ => 0) = (fun _ => 0) by
                simpa only [I_zero] using R_I (fun _ => 0)] at e
          simp only [add] at e
          omega
        rw [h]
        funext t
        change X a t - (R (Y a) t + X a t) = _
        omega, I_R]
  funext t
  simp only [add,sub]; omega

theorem R_H (a : F) : R (H a) = sub (Y (R a)) (Y a) := by
  unfold H
  rw [R_add, R_I]
  funext t
  change R (Y a) t + (X a t - Y a t) = R (Y a) t + X a t - Y a t
  omega

theorem P_J (a : F) : P (J a) = J (R a) := by
  funext w
  induction w generalizing a with
  | nil => rfl
  | cons h w ih =>
    cases h
    · rw [P, show Y (J a) = J (H a) by funext; rfl, ih, R_H,J,H_R]
    · rw [P,show Y (J a) = J (H a) by funext; rfl, ih, R_H,
          show X (J a) = J (Y a) by funext; rfl, J]
      change add (J (sub (Y (R a)) (Y a))) (J (Y a)) w = _
      rw [← J_add,show add (sub (Y (R a)) (Y a)) (Y a) = Y (R a) by
        funext; simp [add,sub]]

theorem H_K (a : F) : H (K a) = add (K a) a := by
  unfold H
  rw [show sub (X (K a)) (Y (K a)) = R a by
        funext t; change K a t + R a t - K a t = _; omega, I_R]
  rfl

theorem L_J (a : F) : L (J a) = J (K a) := by
  funext w
  induction w with
  | nil => rfl
  | cons h w ih =>
    cases h
    · rw [L, ih, J, H_K, J_add]; rfl
    · exact ih

end P8.M
