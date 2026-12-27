import ZZPattern
import ZZTwin

/-! The two descent-top equivalences of Zhang–Zhao.
    The block argument is implemented by matching maximum-deletion histories.
    In particular no equality of unrefined pattern-avoidance counts is assumed. -/

namespace P8.ZZ
open List

def Cell (d b : Bool) (n : Nat) (S : Labels) : Type :=
  {w : Word // Valid d n (pack w) [] ∧ ∀ x, Top b w x ↔ S x}

variable {d b : Bool} {n : Nat} {w : Word} {S : Labels}

theorem valid_pack :
    Valid d n (pack w) [] ↔ IsPerm n w ∧ Avoid w (pat d) := by
  simp [Valid,clear_good,clear_avoid,show Mono d [] by simp [Mono]]

theorem cell_match (v : Cell d b n S) :
    ∃ u : Cell (!d) (!b) n S, Twin d (!d) n (pack v.val) [] (pack u.val) [] := by
  obtain ⟨F,G,h,e,f,g⟩ := twin_exists v.property.1
  obtain ⟨w',rfl,_⟩ := read_pack _ e.2.1 f
  have ge : G = [] := eq_nil_of_length_eq_zero g
  subst G
  have eq : ∀ x, Top (!b) w' x ↔ S x := by
    intro x
    have p := h.tops (b := b) v.property.1 e x
    simp only [append_nil,pack_has] at p
    exact p.symm.trans (v.property.2 x)
  exact ⟨⟨w',e,eq⟩,h⟩

theorem cell_bij : Equip (Cell d b n S) (Cell (!d) (!b) n S) := by
  have inv : ∀ u : Cell (!d) (!b) n S,
      ∃ v : Cell d b n S, Twin (!d) d n (pack u.val) [] (pack v.val) [] := by
    intro u
    cases d <;> cases b <;> exact cell_match u
  refine ⟨fun v ↦ Classical.choose (cell_match v), fun u ↦ Classical.choose (inv u), ?_, ?_⟩
  · intro v
    have h := Classical.choose_spec (cell_match v)
    have k := Classical.choose_spec (inv (Classical.choose (cell_match v)))
    exact Subtype.ext (pack_inj (k.unique (Classical.choose (cell_match v)).property.1 h.swap).1)
  · intro u
    have h := Classical.choose_spec (inv u)
    have k := Classical.choose_spec (cell_match (Classical.choose (inv u)))
    exact Subtype.ext (pack_inj (k.unique (Classical.choose (inv u)).property.1 h.swap).1)

theorem reverse_cell (d : Bool) (n : Nat) (S : Labels) :
    Equip (Fiber n (pat d).reverse (fun w ↦ ∀ x, T w x ↔ S x)) (Cell d true n S) := by
  refine ⟨fun w ↦ ⟨w.val.reverse,valid_pack.mpr ⟨rev_perm w.property.1,?_⟩,?_⟩,
    fun v ↦ ⟨v.val.reverse,rev_perm (valid_pack.mp v.property.1).1,
      rev_avoid (valid_pack.mp v.property.1).2,v.property.2⟩,
    fun w ↦ Subtype.ext (reverse_reverse w.val),fun v ↦ Subtype.ext (reverse_reverse v.val)⟩
  · simpa only [reverse_reverse] using rev_avoid w.property.2.1
  · simpa [Top] using w.property.2.2

theorem plain_cell (d : Bool) (n : Nat) (S : Labels) :
    Equip (Cell d false n S) (Fiber n (pat d) (fun w ↦ ∀ x, T w x ↔ S x)) := by
  exact ⟨fun w ↦ ⟨w.val,(valid_pack.mp w.property.1).1,(valid_pack.mp w.property.1).2,
    w.property.2⟩,
    fun v ↦ ⟨v.val,valid_pack.mpr ⟨v.property.1,v.property.2.1⟩,v.property.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem pair (d : Bool) : DT (pat d).reverse (pat (!d)) :=
  fun n S _ ↦ eq_trans (reverse_cell d n S) (eq_trans cell_bij (plain_cell (!d) n S))

end P8.ZZ

theorem P8.zhangZhao : P8.ZhangZhaoTarget := ⟨P8.ZZ.pair false,P8.ZZ.pair true⟩
