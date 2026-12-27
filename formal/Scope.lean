import Complete

/- Assemble the fibers into a single statistic-preserving bijection. -/
open P8
namespace P8.Scope
abbrev Av (n : Nat) (p : Word) := {w : Word // IsPerm n w ∧ Avoid w p}
def Wilf (p q : Word) : Prop :=
  ∀ n : Nat, ∃ f : Av n p ≃ Av n q, ∀ w, T (f w).val = T w.val

variable {n : Nat} {p q : Word} {K : Type} {s : Word → K}

def pack (n : Nat) (p : Word) (s : Word → K) :
    Av n p ≃ (Σ k : K, Fiber n p (fun w => s w = k)) where
  toFun w := ⟨s w.val, w.val, w.property.1, w.property.2, rfl⟩
  invFun y := ⟨y.2.val, y.2.property.1, y.2.property.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨k,w,hw,ha,rfl⟩
    rfl

theorem combine (h : ∀ k : K, Equip (Fiber n p (fun w => s w = k))
                                     (Fiber n q (fun w => s w = k))) :
    ∃ f : Av n p ≃ Av n q, ∀ w, s (f w).val = s w.val := by
  let e := fun k => asEquiv (h k)
  refine ⟨(pack n p s).trans ((Equiv.sigmaCongrRight e).trans (pack n q s).symm), ?_⟩
  exact fun w => (e (s w.val) ((pack n p s w).2)).property.2.2

theorem literal : DT p q ↔ Wilf p q := by
  constructor
  · intro h n
    apply combine
    intro S
    by_cases hs : InBox n S
    · have conv : ∀ a, Fiber n a (fun w => T w = S) ≃
          Fiber n a (fun w => ∀ x, T w x ↔ S x) := by
        intro a
        apply Equiv.subtypeEquivRight
        intro w
        exact and_congr_right fun _ => and_congr_right fun _ =>
          ⟨fun e x => Iff.of_eq (congrFun e x), fun e => funext fun x => propext (e x)⟩
      exact asEquip ((conv p).trans ((asEquiv (h n S hs)).trans (conv q).symm))
    · have no : ∀ a, Fiber n a (fun w => T w = S) → False := by
        intro a w
        apply hs
        intro x hx
        exact (mem_box w.property.1).mp (top_mem (x:=x) (by rwa [w.property.2.2]))
      exact ⟨fun w => (no p w).elim, fun w => (no q w).elim,
          fun w => (no p w).elim, fun w => (no q w).elim⟩
  · intro h n S _
    obtain ⟨f,hf⟩ := h n
    let F : ∀ a, Fiber n a (fun w => ∀ x, T w x ↔ S x) ≃
        {w : Av n a // ∀ x, T w.val x ↔ S x} :=
      fun _ => ⟨fun w => ⟨⟨w.val,w.property.1,w.property.2.1⟩, w.property.2.2⟩,
        fun w => ⟨w.val.val,w.val.property.1,w.val.property.2,w.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    apply asEquip
    exact (F p).trans ((Equiv.subtypeEquiv f (fun w => by rw [hf])).trans (F q).symm)

theorem burstein11 (hp : IsPerm 4 p) (hq : IsPerm 4 q) : Wilf p q ↔ Together p q :=
  literal.symm.trans (classification p q hp hq)

theorem preserveTogether (n : Nat) : ∃ f : Av n [2,3,1,4] ≃ Av n [3,1,2,4],
    ∀ w, T (f w).val = T w.val ∧ U (f w).val = U w.val ∧
          (f w).val.getLast? = w.val.getLast? := by
  change ∃ f : Av n leftPattern ≃ Av n rightPattern, ∀ w, T (f w).val = T w.val ∧ U (f w).val = U w.val ∧ (f w).val.getLast? = w.val.getLast?
  obtain ⟨f,h⟩ := combine (n:=n) (p:=leftPattern) (q:=rightPattern) (s:=stats) (same_stats joint n)
  refine ⟨f,fun w => ?_⟩
  have t : T (f w).val = T w.val := congrArg Prod.fst (h w)
  have e : (f w).val.getLast? = w.val.getLast? := congrArg Prod.snd (h w)
  exact ⟨t, funext fun x => propext (by simp only [ascent_rule (f w).property.1,
        ascent_rule w.property.1,Last,t,e]), e⟩
end P8.Scope
