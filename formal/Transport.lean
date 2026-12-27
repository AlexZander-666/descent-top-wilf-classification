import Complement
/-! Bijections for unrestricted and reflected label sets. -/
namespace P8

theorem eq_sym {A B : Type} : Equip A B → Equip B A := by
  rintro ⟨f,g,h,k⟩
  exact ⟨g,f,k,h⟩

theorem eq_trans {A B C : Type} : Equip A B → Equip B C → Equip A C := by
  rintro ⟨f,g,h,k⟩ ⟨u,v,r,s⟩
  exact ⟨u ∘ f, g ∘ v, by intro a; simp [r,h], by intro c; simp [k,s]⟩

def reflSet (n : Nat) (S : Labels) : Labels := fun x => 1 ≤ x ∧ x ≤ n ∧ S (n+1-x)

theorem refl_in (n : Nat) (S : Labels) : InBox n (reflSet n S) :=
  fun _ h => ⟨h.1,h.2.1⟩

theorem refl_twice {n : Nat} {S : Labels} (hs : InBox n S) :
    reflSet n (reflSet n S) = S := by
  funext x
  apply propext
  constructor
  · rintro ⟨a,b,_,_,h⟩
    rwa [show n+1-(n+1-x) = x by omega] at h
  · intro h
    obtain ⟨a,b⟩ := hs x h
    exact ⟨a,b,by omega,by omega,by rwa [show n+1-(n+1-x) = x by omega]⟩

theorem comp_pred {w : Word} {n : Nat} {S : Labels} (hw : IsPerm n w) (hs : InBox n S) :
    (∀ x, U w x ↔ S x) ↔ (∀ x, T (compl n w) x ↔ reflSet n S x) := by
  constructor
  · intro h x
    constructor
    · intro t
      have m : x ∈ compl n w := by
        obtain ⟨u,y,v,e,_⟩ := t
        simp [e]
      obtain ⟨a,b⟩ := (mem_box (comp_perm hw)).mp m
      have e := comp_stat (x := n+1-x) hw (by omega)
      rw [show n+1-(n+1-x) = x by omega] at e
      exact ⟨a,b,(h _).mp (e.mp t)⟩
    · rintro ⟨a,b,s⟩
      have e := (comp_stat (x := n+1-x) hw (by omega)).mpr ((h _).mpr s)
      rwa [show n+1-(n+1-x) = x by omega] at e
  · intro h x
    constructor
    · intro u
      have m : x ∈ w := by
        obtain ⟨l,y,v,e,_⟩ := u
        simp [e]
      obtain ⟨a,b⟩ := (mem_box hw).mp m
      have s := ((h _).mp ((comp_stat hw b).mpr u)).2.2
      rwa [show n+1-(n+1-x) = x by omega] at s
    · intro s
      obtain ⟨a,b⟩ := hs x s
      exact (comp_stat hw b).mp ((h _).mpr ⟨by omega,by omega,by
        rwa [show n+1-(n+1-x) = x by omega]⟩)

theorem comp_fiber {n : Nat} {p : Word} {S : Labels} (hp : IsPerm 4 p) (hs : InBox n S) :
    Equip (Fiber n p (fun w => ∀ x, U w x ↔ S x))
      (Fiber n (compl 4 p) (fun w => ∀ x, T w x ↔ reflSet n S x)) := by
  refine ⟨fun w => ⟨compl n w.val, comp_perm w.property.1,
      (comp_avoid w.property.1 hp).mpr w.property.2.1,
      (comp_pred w.property.1 hs).mp w.property.2.2⟩,
    fun w => ⟨compl n w.val, comp_perm w.property.1, ?_, ?_⟩, ?_, ?_⟩
  · apply (comp_avoid (comp_perm w.property.1) hp).mp
    rw [comp_comp w.property.1]
    exact w.property.2.1
  · apply (comp_pred (comp_perm w.property.1) hs).mpr
    rw [comp_comp w.property.1]
    exact w.property.2.2
  · exact fun w => Subtype.ext (comp_comp w.property.1)
  · exact fun w => Subtype.ext (comp_comp w.property.1)

theorem complement : ComplementTarget := by
  refine ⟨fun _ _ _ hw hp => ⟨comp_perm hw,comp_comp hw,comp_avoid hw hp,
    fun _ _ b => comp_stat hw b⟩, ?_⟩
  intro p q hp hq
  constructor
  · intro e n S hs
    have r := eq_trans (eq_sym (comp_fiber hp (refl_in n S)))
      (eq_trans (e n _ (refl_in n S)) (comp_fiber hq (refl_in n S)))
    rwa [refl_twice hs] at r
  · intro e n S hs
    exact eq_trans (comp_fiber hp hs) (eq_trans (e n _ (refl_in n S)) (eq_sym (comp_fiber hq hs)))

theorem dt_sym {p q : Word} (e : DT p q) : DT q p :=
  fun n S h => eq_sym (e n S h)

theorem dt_trans {p q r : Word} (e : DT p q) (f : DT q r) : DT p r :=
  fun n S h => eq_trans (e n S h) (f n S h)

theorem dt_refl (p : Word) : DT p p :=
  fun _ _ _ => ⟨id,id,fun _ => rfl,fun _ => rfl⟩

theorem other_pair (h : MarginalsTarget) : ComplementPairTarget :=
  dt_sym ((complement.2 leftPattern rightPattern (by unfold IsPerm; decide)
    (by unfold IsPerm; decide)).mp h.2)
end P8
