import ZYEmbed

/-! Reversing the word turns incoming statistics into outgoing ones. -/
namespace P8.ZY
variable {d : Bool} {q w : Word} {n x y : Nat}

theorem revSame (h : SameOrder w q) : SameOrder w.reverse q.reverse := by
  obtain ⟨e,h⟩ := h
  refine ⟨by simp [e],?_⟩
  intro i j hi hj
  rw [List.length_reverse] at hi hj
  rw [List.getElem?_reverse (show i < w.length by omega),
    List.getElem?_reverse (show j < w.length by omega),
    List.getElem?_reverse hi, List.getElem?_reverse hj,e]
  exact h _ _ (by omega) (by omega)

theorem revAvoid (h : Avoid w q) : Avoid w.reverse q.reverse := by
  rintro ⟨v,hv,e⟩
  have a := hv.reverse
  have b := revSame e
  rw [List.reverse_reverse] at a b
  exact h ⟨_,a,b⟩

theorem revPerm (h : IsPerm n w) : IsPerm n w.reverse := (List.reverse_perm _).trans h

theorem revEdge (h : Edge w x y) : Edge w.reverse y x := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨r.reverse,l.reverse,by simp⟩

def out (d : Bool) := if d then T else U

theorem revStat : InStat d w y ↔ out d w.reverse y := by
  constructor
  · rintro ⟨x,e,l⟩
    obtain ⟨u,v,h⟩ := revEdge e
    cases d <;> exact ⟨u,x,v,h,by simpa using l⟩
  · intro h
    cases d
    · obtain ⟨u,x,v,e,l⟩ := (show U w.reverse y from h)
      have a := revEdge (show Edge w.reverse y x from ⟨u,v,e⟩)
      rw [List.reverse_reverse] at a
      exact ⟨x,a,l⟩
    · obtain ⟨u,x,v,e,l⟩ := (show T w.reverse y from h)
      have a := revEdge (show Edge w.reverse y x from ⟨u,v,e⟩)
      rw [List.reverse_reverse] at a
      exact ⟨x,a,l⟩

theorem revFiber (d : Bool) (n : Nat) (q : Word) (S : Labels) :
    Equip (Fiber n q (fun w ↦ ∀ x, InStat d w x ↔ S x))
      (Fiber n q.reverse (fun w ↦ ∀ x, out d w x ↔ S x)) := by
  refine ⟨fun w ↦ ⟨w.val.reverse,revPerm w.property.1,revAvoid w.property.2.1,
        fun x ↦ revStat.symm.trans (w.property.2.2 x)⟩,
    fun w ↦ ⟨w.val.reverse,revPerm w.property.1,?_,?_⟩,?_,?_⟩
  · simpa using revAvoid w.property.2.1
  · intro x
    rw [revStat,List.reverse_reverse]
    exact w.property.2.2 x
  · exact fun w ↦ Subtype.ext (List.reverse_reverse _)
  · exact fun w ↦ Subtype.ext (List.reverse_reverse _)

theorem reverseDist (d : Bool) :
    SameDistribution (out d) (pat true).reverse (pat false).reverse := by
  intro n S hs
  exact eq_trans (eq_sym (revFiber d n _ S))
    (eq_trans (incoming d n S hs) (revFiber d n _ S))

theorem upper : DT [2,4,1,3] [1,4,2,3] := reverseDist true

theorem lower : DT [3,1,4,2] [4,1,3,2] :=
  (complement.2 _ _ (revPerm (isPat true)) (revPerm (isPat false))).mp (reverseDist false)

end P8.ZY
