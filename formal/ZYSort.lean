import ZYRule

/-! Reassigning whole blocks by sorting their representatives, followed by
a stable ordering of all letters with the new slot coordinates. -/
namespace P8.ZY
variable {d : Bool} {u v w : Word} {k x y z a b i j : Nat}

open Classical in
noncomputable def slots (k : Nat) (w : Word) :=
  (w.toFinset.filter (L k w)).image (s k w)

theorem slot : i ∈ slots k w ↔ ∃ x, L k w x ∧ s k w x = i := by
  classical
  simp only [slots,Finset.mem_image,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨x,⟨_,hx⟩,e⟩
    exact ⟨x,hx,e⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨x,⟨hx.1,hx⟩,e⟩

theorem L.slotMem (hx : L k w x) : s k w x ∈ slots k w := slot.mpr ⟨_,hx,rfl⟩

open Classical in
noncomputable def Rep (k : Nat) (w : Word) (i : Nat) :=
  if h : i ∈ slots k w then (slot.mp h).choose else 0

theorem rep (h : i ∈ slots k w) : L k w (Rep k w i) ∧ s k w (Rep k w i) = i := by
  simp only [Rep, dif_pos h]
  exact (slot.mp h).choose_spec

def Arranged (d : Bool) (k : Nat) (w : Word) :=
  ∀ ⦃x y⦄, L k w x → L k w y → s k w x < s k w y → cmp d x y

theorem rearrange (D : Finset Nat) (f : Nat → Nat) (h : Set.InjOn f ↑D) :
    ∃ g : Nat → Nat, (∀ i ∈ D, g i ∈ D) ∧ (∀ i ∈ D, ∃ j ∈ D, g j = i) ∧
      (∀ i ∈ D, ∀ j ∈ D, g i < g j ↔ f i < f j) := by
  classical
  let E := D.image f
  have card : E.card = D.card := Finset.card_image_iff.mpr h
  let e : E ≃o D := (E.orderIsoOfFin card).symm.trans (D.orderIsoOfFin rfl)
  let t : (i : Nat) → i ∈ D → E := fun i hi ↦ ⟨f i,Finset.mem_image_of_mem _ hi⟩
  let g := fun i ↦ if hi : i ∈ D then (e (t i hi)).val else 0
  have ge : ∀ i (hi : i ∈ D), g i = (e (t i hi)).val :=
    fun i hi ↦ dif_pos hi
  refine ⟨g,fun i hi ↦ by rw [ge i hi]; exact (e (t i hi)).property,?_,?_⟩
  · intro i hi
    obtain ⟨b,hb⟩ := e.surjective ⟨i,hi⟩
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp b.property
    refine ⟨j,hj,?_⟩
    rw [ge j hj,show t j hj = b from Subtype.ext ej,hb]
  · intro i hi j hj
    rw [ge i hi,ge j hj]
    exact e.lt_iff_lt

theorem obtainSlots (hk : k ∈ w) (r : Rule d k w) :
    ∃ g : Nat → Nat, (∀ i ∈ slots k w, g i ∈ slots k w) ∧
      (∀ i ∈ slots k w, ∃ j ∈ slots k w, g j = i) ∧ Set.InjOn g ↑(slots k w) ∧
      (∀ x y, L k w x → L k w y → g (s k w x) < g (s k w y) → cmp d x y) := by
  let f := fun i ↦ score d k (Rep k w i)
  have inj : Set.InjOn f ↑(slots k w) := by
    intro i hi j hj h
    obtain ⟨a,ea⟩ := rep (show i ∈ slots k w from hi)
    obtain ⟨b,eb⟩ := rep (show j ∈ slots k w from hj)
    have hx := a.2.1
    have hy := b.2.1
    have e : Rep k w i = Rep k w j := by
      unfold f score at h
      split at h <;> omega
    rw [← ea,← eb,e]
  obtain ⟨g,g₁,g₂,lt⟩ := rearrange _ _ inj
  refine ⟨g,g₁,g₂,?_,?_⟩
  · intro i hi j hj e
    have a := lt i hi j hj
    have b := lt j hj i hi
    exact inj hi hj (by omega)
  · intro x y hx hy e
    have a := rep hx.slotMem
    have b := rep hy.slotMem
    have ne : s k w x ≠ s k w y := by intro h; rw [h] at e; omega
    exact (r.uniform hk hx hy a.1 b.1 a.2.symm b.2.symm ne).mpr
      ((score_lt a.1.2.1 b.1.2.1).mp ((lt _ hx.slotMem _ hy.slotMem).mp e))

theorem stable (hw : w.Nodup) (f : Nat → Nat) :
    ∃ v : Word, v.Perm w ∧ ∀ x ∈ w, ∀ y ∈ w,
      (p v x < p v y ↔ f x < f y ∨ (f x = f y ∧ p w x < p w y)) := by
  let le := fun x y ↦ decide (f x < f y ∨ (f x = f y ∧ p w x ≤ p w y))
  let v := w.mergeSort le
  have vp : v.Perm w := List.mergeSort_perm _ _
  have pw : v.Pairwise (fun x y ↦ le x y = true) := by
    apply List.pairwise_mergeSort
    · intro x y z
      simp only [le,decide_eq_true_eq]
      omega
    · intro x y
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      omega
  have rel := (byPos (vp.nodup_iff.mpr hw)).mp pw
  refine ⟨v,vp,?_⟩
  intro x hx y hy
  have vx := vp.mem_iff.mpr hx
  have vy := vp.mem_iff.mpr hy
  by_cases h : x = y
  · subst y; simp
  have nx := strict hx h
  have nv := strict vx h
  have e := rel x vx y vy
  have g := rel y vy x vx
  simp only [le,decide_eq_true_eq] at e g
  omega

theorem sorted (hw : w.Nodup) (hk : k ∈ w) (r : Rule d k w) :
    ∃ v : Word, Match k w v ∧ Arranged d k v := by
  classical
  obtain ⟨g,mem,sur,inj,lt⟩ := obtainSlots hk r
  let f := fun x ↦ if L k w x then 2 * g (s k w x) else 2 * s k w x + 1
  obtain ⟨v,vp,ord⟩ := stable hw f
  have fa : ∀ ⦃a⦄, A k w a → f a = 2 * s k w a + 1 := fun {_} ha ↦ if_neg ha.2
  have fl : ∀ ⦃x⦄, L k w x → f x = 2 * g (s k w x) := fun {_} hx ↦ if_pos hx
  have aa : ∀ ⦃a b⦄, A k w a → A k w b → (p v a < p v b ↔ p w a < p w b) := by
    intro a b ha hb
    have t := ord a ha.1 b hb.1
    rw [fa ha,fa hb] at t
    have := beforeA (x := b) ha
    omega
  have al : ∀ ⦃a x⦄, A k w a → L k w x → (p v a < p v x ↔ s k w a < g (s k w x)) := by
    intro a x ha hx
    have t := ord a ha.1 x hx.1
    rw [fa ha,fl hx] at t
    omega
  have ak := anchor hk (le_refl k)
  have low : ∀ x, L k w x ↔ L k v x := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,e⟩ := slot.mp (mem _ hx.slotMem)
      exact ⟨vp.mem_iff.mpr hx.1,hx.2.1,(al ak hx).mpr (e ▸ (beforeA ak).mp hy.2.2)⟩
    · intro hx
      rcases casesAL (vp.mem_iff.mp hx.1) k with h|h
      · exact False.elim (h.2 ⟨h.1,hx.2.1,(aa ak h).mp hx.2.2⟩)
      · exact h
  have anc : ∀ x, A k w x ↔ A k v x := by
    intro x
    rw [A,A,low,vp.mem_iff]
  have fixed : ∀ ⦃a⦄, A k w a → s k w a = s k v a := by
    intro a ha
    unfold s
    congr 1
    ext b
    rw [memFront,memFront,← anc]
    exact and_congr_right (fun hb ↦ (aa hb ha).symm)
  have move : ∀ ⦃x⦄, L k w x → s k v x = g (s k w x) := by
    intro x hx
    obtain ⟨y,hy,e⟩ := slot.mp (mem _ hx.slotMem)
    have pf : front k v x = front k w y := by
      ext a
      rw [memFront,memFront,← anc]
      exact and_congr_right (fun ha ↦ by rw [al ha hx,beforeA ha,e])
    exact (congrArg Finset.card pf).trans e
  refine ⟨v,⟨vp.symm,low,fun ha ↦ fixed ha,?_,?_,?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨j,hj,ej⟩ := sur _ hx.slotMem
    obtain ⟨y,hy,e⟩ := slot.mp hj
    exact ⟨y,(low y).mp hy,by rw [move hy,e,ej]⟩
  · intro x hx
    have a := (low x).mpr hx
    rw [move a]
    exact slot.mp (mem _ a.slotMem)
  · intro x y hx hy
    rw [move hx, move hy]
    exact ⟨congrArg g,inj hx.slotMem hy.slotMem⟩
  · intro x y hx hy e
    rw [ord x hx.1 y hy.1, fl hx, fl hy,e]
    simp
  · intro x y hx hy h
    have a := (low x).mpr hx
    have b := (low y).mpr hy
    rw [move a,move b] at h
    exact lt x y a b h
end P8.ZY
