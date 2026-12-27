import Std

/- Internal contract for problem 8. These are goal statements, not proofs.
   No external theorem or enumeration output is assumed. -/
namespace P8

abbrev Word := List Nat
abbrev Labels := Nat → Prop

def IsPerm (n : Nat) (w : Word) : Prop := w.Perm (List.range' 1 n)
def InBox (n : Nat) (S : Labels) : Prop := ∀ x, S x → 1 ≤ x ∧ x ≤ n

def SameOrder (u q : Word) : Prop :=
  u.length = q.length ∧
  ∀ i j : Nat, i < q.length → j < q.length →
    (u[i]?.getD 0 < u[j]?.getD 0 ↔ q[i]?.getD 0 < q[j]?.getD 0)

def Avoid (w q : Word) : Prop :=
  ¬ ∃ v : Word, v.Sublist w ∧ SameOrder v q

def T (w : Word) (x : Nat) : Prop :=
  ∃ (u : Word) (y : Nat) (v : Word), w = u ++ (x :: y :: v) ∧ y < x

def U (w : Word) (x : Nat) : Prop :=
  ∃ (u : Word) (y : Nat) (v : Word), w = u ++ (x :: y :: v) ∧ x < y

def Last (w : Word) (x : Nat) : Prop := w.getLast? = some x

def Equip (A B : Type) : Prop :=
  ∃ (f : A → B) (g : B → A), (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b)

def Fiber (n : Nat) (q : Word) (P : Word → Prop) : Type :=
  {w : Word // IsPerm n w ∧ Avoid w q ∧ P w}

def SameDistribution (s : Word → Labels) (p q : Word) : Prop :=
  ∀ (n : Nat) (S : Labels), InBox n S →
    Equip (Fiber n p (fun w => ∀ x, s w x ↔ S x))
          (Fiber n q (fun w => ∀ x, s w x ↔ S x))

def DT := SameDistribution T
def AB := SameDistribution U

def big : List (List Word) :=
  [[[1,2,4,3],[3,4,1,2]],
   [[1,4,2,3],[2,4,1,3]],
   [[2,1,4,3],[3,4,2,1]],
   [[2,3,1,4],[3,1,2,4]],
   [[2,4,3,1],[3,1,4,2],[3,2,4,1],[4,1,3,2]]]

def Together (p q : Word) : Prop :=
  p = q ∨ ∃ g ∈ big, p ∈ g ∧ q ∈ g

def leftPattern : Word := [2,3,1,4]
def rightPattern : Word := [3,1,2,4]

def MarkedTarget : Prop :=
  ∀ (n : Nat) (D : Labels) (r : Nat), InBox n D → 1 ≤ r → r ≤ n → ¬ D r →
    Equip (Fiber n leftPattern (fun w => (∀ x, D x → T w x) ∧ Last w r))
          (Fiber n rightPattern (fun w => (∀ x, D x → T w x) ∧ Last w r))

def JointTarget : Prop :=
  ∀ (n : Nat) (S : Labels) (r : Nat), InBox n S → 1 ≤ r → r ≤ n →
    Equip (Fiber n leftPattern (fun w => (∀ x, T w x ↔ S x) ∧ Last w r))
          (Fiber n rightPattern (fun w => (∀ x, T w x ↔ S x) ∧ Last w r))

def MarginalsTarget : Prop :=
  DT leftPattern rightPattern ∧ AB leftPattern rightPattern

def compl (n : Nat) (w : Word) : Word := w.map (fun x => n+1-x)

def ComplementTarget : Prop :=
  (∀ (n : Nat) (w p : Word), IsPerm n w → IsPerm 4 p →
    IsPerm n (compl n w) ∧ compl n (compl n w) = w ∧
    (Avoid (compl n w) (compl 4 p) ↔ Avoid w p) ∧
    (∀ x, 1 ≤ x → x ≤ n → (T (compl n w) (n+1-x) ↔ U w x))) ∧
  (∀ p q : Word, IsPerm 4 p → IsPerm 4 q → (AB p q ↔ DT (compl 4 p) (compl 4 q)))

def ComplementPairTarget : Prop := DT [2,4,3,1] [3,2,4,1]

def ZhangZhaoTarget : Prop :=
  DT [2,1,4,3] [3,4,2,1] ∧ DT [1,2,4,3] [3,4,1,2]

def ZhouZangYanTarget : Prop :=
  DT [3,1,4,2] [3,2,4,1] ∧ DT [3,1,4,2] [4,1,3,2] ∧ DT [2,4,1,3] [1,4,2,3]

def Exact (n : Nat) (p : Word) (S : Labels) (k : Nat) : Prop :=
  Equip (Fiber n p (fun w => ∀ x, T w x ↔ S x)) (Fin k)

def SeparationTarget : Prop :=
  ∀ p q : Word, IsPerm 4 p → IsPerm 4 q → ¬ Together p q →
    ∃ (n : Nat) (S : Labels) (i j : Nat),
      4 ≤ n ∧ n ≤ 8 ∧ InBox n S ∧ i ≠ j ∧ Exact n p S i ∧ Exact n q S j

def ClassificationTarget : Prop :=
  ∀ p q : Word, IsPerm 4 p → IsPerm 4 q → (DT p q ↔ Together p q)

#print IsPerm
#print SameOrder
#print Avoid
#print T
#print U
#print Equip
#print Fiber
#print SameDistribution
#print Together
#print big
#print MarkedTarget
#print JointTarget
#print MarginalsTarget
#print ComplementTarget
#print ComplementPairTarget
#print ZhangZhaoTarget
#print ZhouZangYanTarget
#print Exact
#print SeparationTarget
#print ClassificationTarget
end P8
