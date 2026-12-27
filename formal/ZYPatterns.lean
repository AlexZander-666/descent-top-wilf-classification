import ZYRule
/-! Translating the mixed rule at its two extreme thresholds back to
classical four-letter sublist avoidance in the original contract. -/
namespace P8.ZY
variable {d : Bool} {u v w : Word} {n x y z a b i j : Nat}

def pat (d : Bool) : Word := if d then [3,1,4,2] else [3,2,4,1]

theorem isPat (d : Bool) : IsPerm 4 (pat d) := by
  cases d <;> unfold IsPerm pat <;> decide

theorem patSame :
    SameOrder [a,x,b,y] (pat d) ↔ x < a ∧ y < a ∧ a < b ∧ cmp d x y := by
  constructor
  · rintro ⟨_,e⟩
    cases d
    · exact ⟨e 1 0 (by decide) (by decide) |>.mpr (by decide),
        e 3 0 (by decide) (by decide) |>.mpr (by decide),
        e 0 2 (by decide) (by decide) |>.mpr (by decide),
        e 3 1 (by decide) (by decide) |>.mpr (by decide)⟩
    · exact ⟨e 1 0 (by decide) (by decide) |>.mpr (by decide),
        e 3 0 (by decide) (by decide) |>.mpr (by decide),
        e 0 2 (by decide) (by decide) |>.mpr (by decide),
        e 1 3 (by decide) (by decide) |>.mpr (by decide)⟩
  · rintro ⟨l,r,g,t⟩
    have e : (pat d).length = 4 := by cases d <;> rfl
    refine ⟨e.symm,?_⟩
    intro i j hi hj
    rw [e] at hi hj
    have four : ∀ k : Nat, k < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      intro k h; omega
    rcases four i hi with rfl|rfl|rfl|rfl <;> rcases four j hj with rfl|rfl|rfl|rfl <;>
      cases d <;> simp [cmp,pat] at t ⊢ <;> omega

theorem idxOrder (hw : w.Nodup) : w.Pairwise (fun x y ↦ p w x < p w y) :=
  (byPos hw).mpr (by intros; assumption)

theorem ofOrdered (hw : w.Nodup) (h : v ⊆ w)
    (e : v.Pairwise (fun x y ↦ p w x < p w y)) : v.Sublist w := by
  let l := w.filter (fun x ↦ decide (x ∈ v))
  have sl : l.Sublist w := List.filter_sublist
  have nd : v.Nodup := e.imp (fun {x y} lt he ↦ (ne_of_lt lt) (congrArg (p w) he))
  have pe : v.Perm l := by
    apply (List.perm_ext_iff_of_nodup nd (hw.sublist sl)).mpr
    intro x
    simp only [l,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun hx ↦ ⟨h hx,hx⟩,And.right⟩
  have eq := List.Perm.eq_of_pairwise (fun _ _ _ _ g f ↦ by omega) e
    ((idxOrder hw).sublist sl) pe
  exact eq.symm ▸ sl

theorem getFour (h : w.length = 4) : ∃ a x b y : Nat, w = [a,x,b,y] := by
  rcases w with _|⟨a,_|⟨x,_|⟨b,_|⟨y,_|⟨z,zs⟩⟩⟩⟩⟩ <;> simp at h ⊢

theorem avoid_iff (hw : w.Nodup) :
    Avoid w (pat d) ↔ ∀ x ∈ w, ∀ y ∈ w, Hit 0 w x y → ¬ cmp d x y := by
  constructor
  · rintro h x hx y hy ⟨a,ha,b,hb,e,f,g,_,tx,ty,u⟩ c
    refine h ⟨[a,x,b,y],ofOrdered hw ?_ ?_,patSame.mpr ⟨tx,ty,u,c⟩⟩
    · intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl|rfl <;> assumption
    · simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,List.Pairwise.nil]
      grind
  · rintro h ⟨v,hv,sv⟩
    have e : v.length = 4 := sv.1.trans (by cases d <;> rfl)
    obtain ⟨a,x,b,y,rfl⟩ := getFour e
    obtain ⟨tx,ty,u,c⟩ := patSame.mp sv
    have t := (idxOrder hw).sublist hv
    simp at t
    exact h x (hv.subset (by simp)) y (hv.subset (by simp))
      ⟨a,hv.subset (by simp),b,hv.subset (by simp),by grind,by grind,by grind,
        by omega,tx,ty,u⟩ c

theorem nd (hw : IsPerm n w) : w.Nodup := hw.nodup_iff.mpr (List.nodup_range' 1)

theorem start (hw : IsPerm n w) (h : Avoid w (pat d)) : Rule d n w := by
  intro x hx y hy hit
  refine iff_of_false ((avoid_iff (nd hw)).mp h x hx y hy hit) ?_
  rintro ⟨a,ha,_,_,_,_,_,g,_⟩
  exact not_lt_of_ge ((mem_box hw).mp ha).2 g

theorem finish (hw : w.Nodup) (h : Rule d 0 w) : Avoid w (pat (!d)) := by
  apply (avoid_iff hw).mpr
  intro x hx y hy hit c
  have ne : x ≠ y := by rintro rfl; exact lt_irrefl _ hit.order
  exact ((cmpFlip ne).mp c) ((h x hx y hy hit).mpr hit)

end P8.ZY
