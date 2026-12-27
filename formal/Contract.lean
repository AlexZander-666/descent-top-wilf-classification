import Complete

/- Assignment tests against the nine original goals and against statements
   with the essential quantifiers and pattern literals written out. -/
open P8

example : MarkedTarget := marked
example : JointTarget := joint
example : MarginalsTarget := both_marginals
example : ComplementTarget := complement
example : ComplementPairTarget := marked_complement
example : ZhangZhaoTarget := zhangZhao
example : ZhouZangYanTarget := zhouZangYan
example : SeparationTarget := separation
example : ClassificationTarget := classification

example : ∀ n (D : Nat → Prop) r, (∀ x, D x → 1 ≤ x ∧ x ≤ n) → 1 ≤ r → r ≤ n → ¬D r →
    Equip (Fiber n [2,3,1,4] (fun w => (∀ x, D x → T w x) ∧ w.getLast? = some r))
          (Fiber n [3,1,2,4] (fun w => (∀ x, D x → T w x) ∧ w.getLast? = some r)) := marked

example : ∀ n (S : Nat → Prop) r, (∀ x, S x → 1 ≤ x ∧ x ≤ n) → 1 ≤ r → r ≤ n →
    Equip (Fiber n [2,3,1,4] (fun w => (∀ x, T w x ↔ S x) ∧ w.getLast? = some r))
          (Fiber n [3,1,2,4] (fun w => (∀ x, T w x ↔ S x) ∧ w.getLast? = some r)) := joint

example : SameDistribution T [2,3,1,4] [3,1,2,4] ∧
          SameDistribution U [2,3,1,4] [3,1,2,4] := both_marginals

example :
    (∀ (n : Nat) (w p : Word), IsPerm n w → IsPerm 4 p →
      IsPerm n (compl n w) ∧ compl n (compl n w) = w ∧
      (Avoid (compl n w) (compl 4 p) ↔ Avoid w p) ∧
      (∀ x, 1 ≤ x → x ≤ n → (T (compl n w) (n+1-x) ↔ U w x))) ∧
    (∀ p q : Word, IsPerm 4 p → IsPerm 4 q →
      (SameDistribution U p q ↔ SameDistribution T (compl 4 p) (compl 4 q))) := complement

example : SameDistribution T [2,4,3,1] [3,2,4,1] := marked_complement
example : SameDistribution T [2,1,4,3] [3,4,2,1] ∧
          SameDistribution T [1,2,4,3] [3,4,1,2] := zhangZhao
example : SameDistribution T [3,1,4,2] [3,2,4,1] ∧
          SameDistribution T [3,1,4,2] [4,1,3,2] ∧
          SameDistribution T [2,4,1,3] [1,4,2,3] := zhouZangYan

example : ∀ p q : Word, IsPerm 4 p → IsPerm 4 q → ¬ Together p q →
    ∃ (n : Nat) (S : Labels) (i j : Nat), 4 ≤ n ∧ n ≤ 8 ∧ InBox n S ∧ i ≠ j ∧
      Equip (Fiber n p (fun w => ∀ x, T w x ↔ S x)) (Fin i) ∧
      Equip (Fiber n q (fun w => ∀ x, T w x ↔ S x)) (Fin j) := separation

example :
    let tops := fun (w : List Nat) (x : Nat) =>
      ∃ (l : List Nat) (y : Nat) (v : List Nat), w = l ++ x::y::v ∧ y < x
    let avoid := fun (w p : List Nat) =>
      ¬ ∃ v : List Nat, v.Sublist w ∧ v.length = p.length ∧
        ∀ i j : Nat, i < p.length → j < p.length →
          (v[i]?.getD 0 < v[j]?.getD 0 ↔ p[i]?.getD 0 < p[j]?.getD 0)
    let cell := fun n (S : Nat → Prop) p =>
      {w : List Nat // w.Perm (List.range' 1 n) ∧ avoid w p ∧ ∀ x, tops w x ↔ S x}
    ∀ p q : List Nat, p.Perm (List.range' 1 4) → q.Perm (List.range' 1 4) →
      ((∀ (n : Nat) (S : Nat → Prop), (∀ x, S x → 1 ≤ x ∧ x ≤ n) →
        ∃ (f : cell n S p → cell n S q) (g : cell n S q → cell n S p),
          (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b)) ↔
        p = q ∨ ∃ g ∈ [[[1,2,4,3],[3,4,1,2]],
                       [[1,4,2,3],[2,4,1,3]],
                       [[2,1,4,3],[3,4,2,1]],
                       [[2,3,1,4],[3,1,2,4]],
                       [[2,4,3,1],[3,1,4,2],[3,2,4,1],[4,1,3,2]]],
          p ∈ g ∧ q ∈ g) := classification
