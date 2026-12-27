import Classification
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Permutation

/-! Finite cancellation turns required tops into exact sets one coordinate at a time. -/
namespace P8

theorem asEquip {A B : Type} (e : A ≃ B) : Equip A B :=
  ⟨e, e.symm, e.left_inv, e.right_inv⟩

noncomputable def asEquiv {A B : Type} (h : Equip A B) : A ≃ B :=
  Classical.choice (show Nonempty (A ≃ B) by
    obtain ⟨f,g,a,b⟩ := h
    exact ⟨⟨f,g,a,b⟩⟩)

theorem finite_fiber (n : Nat) (p : Word) (P : Word → Prop) : Finite (Fiber n p P) := by
  let s := (List.range' 1 n).permutations.toFinset
  let f : Fiber n p P → ↥s := fun x => ⟨x.val,
    List.mem_toFinset.mpr (List.mem_permutations.mpr x.property.1)⟩
  exact Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun x : ↥s => x.val) e))

theorem cancel {A B : Type} [Finite A] [Finite B] (P : A → Prop) (Q : B → Prop)
    (e : Equip A B) (f : Equip (Subtype P) (Subtype Q)) :
    Equip {a // ¬ P a} {b // ¬ Q b} := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  apply asEquip
  apply Fintype.equivOfCardEq
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
    Fintype.card_congr (asEquiv e), Fintype.card_congr (asEquiv f)]

def balanced (n : Nat) (P : Word → Prop) : Prop :=
  Equip (Fiber n leftPattern P) (Fiber n rightPattern P)

theorem reshape {n : Nat} {P Q : Word → Prop} (e : balanced n P)
    (h : ∀ w, IsPerm n w → (P w ↔ Q w)) : balanced n Q := by
  have f : ∀ p, Equip (Fiber n p P) (Fiber n p Q) := by
    intro p
    apply asEquip
    apply Equiv.subtypeEquivRight
    intro w
    exact and_congr_right fun hw => and_congr_right fun _ => h w hw
  exact eq_trans (eq_sym (f _)) (eq_trans e (f _))

theorem split_fiber (n : Nat) (p : Word) (P Q : Word → Prop) :
    Equip {w : Fiber n p P // Q w.val} (Fiber n p (fun w => P w ∧ Q w)) := by
  refine ⟨fun w => ⟨w.val.val,w.val.property.1,w.val.property.2.1,w.val.property.2.2,w.property⟩,
    fun w => ⟨⟨w.val,w.property.1,w.property.2.1,w.property.2.2.1⟩,w.property.2.2.2⟩,?_,?_⟩
  · intro w; rfl
  · intro w; rfl

theorem exclude {n : Nat} {P Q : Word → Prop} (e : balanced n P)
    (f : balanced n (fun w => P w ∧ Q w)) : balanced n (fun w => P w ∧ ¬ Q w) := by
  have := finite_fiber n leftPattern P
  have := finite_fiber n rightPattern P
  have h := cancel (fun w : Fiber n leftPattern P => Q w.val)
    (fun w : Fiber n rightPattern P => Q w.val) e
    (eq_trans (split_fiber n _ P Q) (eq_trans f (eq_sym (split_fiber n _ P Q))))
  exact eq_trans (eq_sym (split_fiber n _ P (fun w => ¬ Q w)))
    (eq_trans h (split_fiber n _ P (fun w => ¬ Q w)))

theorem top_mem {w : Word} {x : Nat} (h : T w x) : x ∈ w := by
  obtain ⟨l,y,r,rfl,_⟩ := h
  simp

theorem not_last {n x : Nat} {w : Word} (hw : IsPerm n w) (e : Last w x) :
    ¬ T w x := by
  rintro ⟨l,y,r,rfl,_⟩
  have nd := hw.nodup_iff.mpr (List.nodup_range' 1)
  have ne := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have el : (y :: r).getLast? = some x := by
    simpa [Last,List.getLast?_append,List.getLast?_cons] using e
  obtain ⟨z,hz⟩ := List.getLast?_eq_some_iff.mp el
  exact ne (by rw [hz]; simp)

theorem vacuous {n : Nat} {P : Word → Prop} (h : ∀ w, IsPerm n w → ¬ P w) : balanced n P := by
  have a : ∀ p, Fiber n p P → False := fun _ w => h _ w.property.1 w.property.2.2
  exact ⟨fun w => False.elim (a _ w), fun w => False.elim (a _ w),
    fun w => False.elim (a _ w), fun w => False.elim (a _ w)⟩

def partialT (D : Labels) (r k : Nat) (w : Word) : Prop :=
  (∀ x, D x → T w x) ∧ Last w r ∧ ∀ x, x ≤ k → T w x → D x

theorem invert (h : MarkedTarget) {n r : Nat} (a : 1 ≤ r) (b : r ≤ n) (k : Nat) (hk : k ≤ n) :
    ∀ D : Labels, InBox n D → balanced n (partialT D r k) := by
  classical
  induction k with
  | zero =>
    intro D box
    by_cases hr : D r
    · exact vacuous fun w hw ht => not_last hw ht.2.1 (ht.1 r hr)
    apply reshape (P := fun w => (∀ x, D x → T w x) ∧ Last w r) (h n D r box a b hr)
    intro w hw
    exact ⟨fun e => ⟨e.1,e.2,fun x hx tx => by
      have := (mem_box hw).mp (top_mem tx)
      omega⟩,fun e => ⟨e.1,e.2.1⟩⟩
  | succ k ih =>
    intro D box
    have base := ih (by omega) D box
    by_cases d : D (k+1)
    · apply reshape base
      intro w _
      unfold partialT
      constructor
      · exact fun e => ⟨e.1,e.2.1,fun x hx t => by
          by_cases u : x = k+1
          · exact u.symm ▸ d
          exact e.2.2 x (by omega) t⟩
      · exact fun e => ⟨e.1,e.2.1,fun x hx => e.2.2 x (by omega)⟩
    have plus := ih (by omega) (fun x => D x ∨ x = k+1)
      (by rintro x (dx|rfl); exact box x dx; omega)
    have pos : balanced n (fun w => partialT D r k w ∧ T w (k+1)) := by
      apply reshape plus
      intro w _
      unfold partialT
      constructor
      · exact fun e => ⟨⟨fun x dx => e.1 x (.inl dx),e.2.1,fun x hx tx =>
          (e.2.2 x hx tx).resolve_right (by omega)⟩, e.1 _ (.inr rfl)⟩
      · rintro ⟨e,t⟩
        exact ⟨fun x dx => dx.elim (e.1 x) (fun u => u.symm ▸ t),e.2.1,
          fun x hx tx => .inl (e.2.2 x hx tx)⟩
    apply reshape (exclude (Q := fun w => T w (k+1)) base pos)
    intro w _
    unfold partialT
    constructor
    · rintro ⟨e,t⟩
      exact ⟨e.1,e.2.1,fun x hx tx => e.2.2 x (by
        have : x ≠ k+1 := fun u => t (u ▸ tx)
        omega) tx⟩
    · exact fun e => ⟨⟨e.1,e.2.1,fun x hx => e.2.2 x (by omega)⟩,fun t => d (e.2.2 _ le_rfl t)⟩

theorem joint_of_marked (h : MarkedTarget) : JointTarget := by
  intro n S r box a b
  apply reshape (invert h a b n le_rfl S box)
  intro w hw
  exact ⟨fun e => ⟨fun x => ⟨fun tx => e.2.2 x ((mem_box hw).mp (top_mem tx)).2 tx,
    e.1 x⟩,e.2.1⟩,fun e => ⟨fun x => (e.1 x).mpr,e.2,fun x _ => (e.1 x).mp⟩⟩
end P8
