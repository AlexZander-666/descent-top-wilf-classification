import ZYSort
/-! A high letter with an earlier high witness before k cuts the low slots
into two groups. No block can move across this cut under the reordering. -/
namespace P8.ZY
variable {d : Bool} {u v w : Word} {k x y z a b i j : Nat}

def Cut (d : Bool) (k : Nat) (w : Word) :=
  ∀ ⦃a b x y⦄, a ∈ w → b ∈ w → k < a → a < b → p w a < p w k →
    L k w x → L k w y → p w x < p w b → p w b < p w y → cmp d x y

theorem Rule.cut (r : Rule d k w) : Cut d k w := by
  intro a b x y ha hb t u e hx hy f g
  have h : Hit k w x y :=
    ⟨a,ha,b,hb,lt_trans e hx.2.2,f,g,t,lt_trans hx.2.1 t,lt_trans hy.2.1 t,u⟩
  exact (r x hx.1 y hy.1 h.zero).mpr h

theorem Arranged.cut (r : Arranged d k w) : Cut d k w := by
  intro a b x y _ hb t u _ hx hy f g
  have ab := anchor (k := k) hb (by omega)
  exact r hx hy (lt_of_le_of_lt ((afterL ab hx).mp f) ((beforeA ab).mp g))

theorem Match.cut (m : Match k w v) (hk : k ∈ w) (cw : Cut d k w) (cv : Cut d k v)
    (ha : a ∈ w) (hb : b ∈ w) (t : k < a) (u : a < b) (e : p w a < p w k)
    (hy : L k w y) (g : p w b < p w y) : p v b < p v y := by
  classical
  have ab := anchor (k := k) hb (by omega)
  have fb := m.fixed ab
  have bv := (m.anc b).mp ab
  have yv := (m.low y).mp hy
  by_contra hn
  have yy : s k v y ≤ s k v b := by rw [beforeA bv] at hn; omega
  have gg := (beforeA ab).mp g
  have stayed : ∀ x, L k w x → s k w x ≤ s k w b → s k v x ≤ s k v b := by
    intro x hx h
    by_contra bad
    have xw := cw ha hb t u e hx hy ((afterL ab hx).mpr h) g
    have xv := cv (m.perm.mem_iff.mp ha) (m.perm.mem_iff.mp hb) t u
      ((m.aa (anchor ha t.le) (anchor hk (le_refl k))).mp e) yv ((m.low _).mp hx)
      ((afterL bv yv).mpr yy) ((beforeA bv).mpr (by omega))
    exact asym xw xv
  let D := (slots k w).filter (fun i ↦ i ≤ s k w b)
  let f := fun i ↦ s k v (Rep k w i)
  have inj : Set.InjOn f ↑D := by
    intro i hi j hj he
    obtain ⟨x,ex⟩ := rep (Finset.mem_filter.mp (show i ∈ D from hi)).1
    obtain ⟨z,ez⟩ := rep (Finset.mem_filter.mp (show j ∈ D from hj)).1
    exact ex.symm.trans (((m.block x z).mpr he).trans ez)
  have proper : D.image f ⊂ D := by
    constructor
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨jl,le⟩ := Finset.mem_filter.mp hj
      obtain ⟨x,ex⟩ := rep jl
      have h := stayed _ x (by omega)
      obtain ⟨z,hz,ez⟩ := m.bwd ((m.low _).mp x)
      exact Finset.mem_filter.mpr ⟨slot.mpr ⟨z,hz,ez⟩,by unfold f; omega⟩
    · intro subset
      obtain ⟨z,hz,ez⟩ := m.bwd yv
      have ide : s k v y ∈ D := Finset.mem_filter.mpr ⟨slot.mpr ⟨z,hz,ez⟩,by omega⟩
      obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp (subset ide)
      obtain ⟨jl,le⟩ := Finset.mem_filter.mp hj
      obtain ⟨x,ex⟩ := rep jl
      have := (m.block x hy).mpr ej
      omega
  exact (ne_of_lt (Finset.card_lt_card proper)) (Finset.card_image_iff.mpr inj)

def Separated (k : Nat) (w : Word) :=
  ∀ ⦃x y z⦄, L k w x → L k w y → L k w z → s k w x = s k w y →
    s k w z ≠ s k w x → ¬ (x < z ∧ z < y)

theorem Arranged.sep (r : Arranged d k w) : Separated k w := by
  intro x y z hx hy hz e ne tc
  rcases lt_or_gt_of_ne ne with g|g
  · have a := r hz hx g
    have b := r hz hy (by omega)
    cases d <;> simp [cmp] at a b <;> omega
  · have a := r hx hz g
    have b := r hy hz (by omega)
    cases d <;> simp [cmp] at a b <;> omega

theorem Match.sep (m : Match k w v) (r : Separated k v) : Separated k w := by
  intro x y z hx hy hz e ne
  exact r ((m.low _).mp hx) ((m.low _).mp hy) ((m.low _).mp hz)
    ((m.block hx hy).mp e) (fun h ↦ ne ((m.block hz hx).mpr h))

end P8.ZY
