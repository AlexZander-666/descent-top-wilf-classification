import ZYStep
import ZYPatterns
import ZYAdj

/-! Chaining the one-step injections, once in each comparison direction. -/
namespace P8.ZY
variable {d : Bool} {u v w : Word} {k n x y z a b i j : Nat}
variable {P : Word → Prop}

def Stable (P : Word → Prop) : Prop :=
  ∀ ⦃k : Nat⦄ ⦃w v : Word⦄, Match k w v → w.Nodup → P w → P v

def Stage (d : Bool) (n k : Nat) (P : Word → Prop) :=
  {w : Word // IsPerm n w ∧ Rule d k w ∧ P w}

theorem embedStep (d : Bool) (hp : Stable P) (h : k+1 ≤ n) :
    Nonempty (Stage d n (k+1) P ↪ Stage d n k P) := by
  have ex : ∀ w : Stage d n (k+1) P, ∃ v : Stage d n k P, Match (k+1) w.val v.val := by
    intro w
    obtain ⟨hw,r,pw⟩ := w.property
    have hk := (mem_box hw).mpr (show 1 ≤ k+1 ∧ k+1 ≤ n from ⟨by omega,h⟩)
    obtain ⟨v,m,arr⟩ := sorted (nd hw) hk r
    exact ⟨⟨v,m.perm.symm.trans hw,m.step hk r arr,hp m (nd hw) pw⟩,m⟩
  choose f hf using ex
  refine ⟨⟨f,?_⟩⟩
  intro u w e
  have a := hf u
  rw [e] at a
  have hw := u.property.1
  have hk := (mem_box hw).mpr (show 1 ≤ k+1 ∧ k+1 ≤ n from ⟨by omega,h⟩)
  exact Subtype.ext ((a.trans (hf w).symm).unique (nd hw) hk u.property.2.1 w.property.2.1)

theorem embedSteps (d : Bool) (hp : Stable P) (h : k ≤ n) :
    Nonempty (Stage d n k P ↪ Stage d n 0 P) := by
  induction k with
  | zero => exact ⟨Function.Embedding.refl _⟩
  | succ k ih =>
    obtain ⟨f⟩ := embedStep d hp h
    obtain ⟨g⟩ := ih (by omega)
    exact ⟨f.trans g⟩

theorem embedAvoid (d : Bool) (n : Nat) (hp : Stable P) :
    Nonempty (Fiber n (pat d) P ↪ Fiber n (pat (!d)) P) := by
  let f : Fiber n (pat d) P ↪ Stage d n n P :=
    ⟨fun w ↦ ⟨w.val,w.property.1,start w.property.1 w.property.2.1,w.property.2.2⟩,
      fun _ _ e ↦ Subtype.ext (congrArg (fun w : Stage d n n P ↦ w.val) e)⟩
  let g : Stage d n 0 P ↪ Fiber n (pat (!d)) P :=
    ⟨fun w ↦ ⟨w.val,w.property.1,finish (nd w.property.1) w.property.2.1,w.property.2.2⟩,
      fun _ _ e ↦ Subtype.ext (congrArg (fun w : Fiber n (pat (!d)) P ↦ w.val) e)⟩
  obtain ⟨a⟩ := embedSteps d hp (le_refl n)
  exact ⟨(f.trans a).trans g⟩

theorem equipAvoid (n : Nat) (hp : Stable P) : Equip (Fiber n (pat true) P) (Fiber n (pat false) P) := by
  obtain ⟨f⟩ := embedAvoid true n hp
  obtain ⟨g⟩ := embedAvoid false n hp
  obtain ⟨h,hh⟩ := Function.Embedding.schroeder_bernstein f.injective g.injective
  let e := Equiv.ofBijective h hh
  exact ⟨e,e.symm,e.symm_apply_apply,e.apply_symm_apply⟩

theorem top : DT (pat true) (pat false) := by
  intro n S _
  apply equipAvoid
  intro k w v m hw h x
  exact (Iff.intro (m.symm.top (m.perm.nodup_iff.mp hw)) (m.top hw)).trans (h x)

theorem incoming (d : Bool) : SameDistribution (InStat d) (pat true) (pat false) := by
  intro n S _
  apply equipAvoid
  intro k w v m hw h x
  exact (Iff.intro (m.symm.inStat (m.perm.nodup_iff.mp hw)) (m.inStat hw)).trans (h x)

end P8.ZY
