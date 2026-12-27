import Targets

/-! Complementation on the exact domains of the submitted targets. -/
namespace P8

theorem mem_box {w : Word} {n x : Nat} (hw : IsPerm n w) :
    x ∈ w ↔ 1 ≤ x ∧ x ≤ n := by
  rw [hw.mem_iff, List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨x-1, by omega, by omega⟩

theorem comp_perm {w : Word} {n : Nat} (hw : IsPerm n w) : IsPerm n (compl n w) := by
  have nd : w.Nodup := hw.nodup_iff.mpr (List.nodup_range' 1)
  have nc : (compl n w).Nodup := by
    unfold compl List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb h
    have := (mem_box hw).mp ha
    have := (mem_box hw).mp hb
    simp only [ne_eq]
    omega
  apply List.Perm.trans _ hw
  apply (List.perm_ext_iff_of_nodup nc nd).mpr
  intro x
  rw [compl, List.mem_map, mem_box hw]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := (mem_box hw).mp hy
    omega
  · intro h
    exact ⟨n+1-x, (mem_box hw).mpr (by omega), by omega⟩

theorem comp_comp {w : Word} {n : Nat} (hw : IsPerm n w) :
    compl n (compl n w) = w := by
  unfold compl
  rw [List.map_map]
  exact (List.map_congr_left (g := id) (l := w) (by
    intro x hx
    have := (mem_box hw).mp hx
    simp only [Function.comp_apply, id_eq]
    omega)).trans (List.map_id w)

theorem reverse_cmp {n : Nat} {w : Word} (h : ∀ x ∈ w, x ≤ n)
    {i j : Nat} (hi : i < w.length) (hj : j < w.length) :
    ((compl n w)[i]?.getD 0 < (compl n w)[j]?.getD 0 ↔
      w[j]?.getD 0 < w[i]?.getD 0) := by
  have bi := h _ (List.getElem_mem hi)
  have bj := h _ (List.getElem_mem hj)
  simp [compl, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  omega

theorem comp_order {n : Nat} {w p v : Word} (hw : IsPerm n w) (hp : IsPerm 4 p)
    (hv : v.Sublist w) : SameOrder (compl n v) (compl 4 p) ↔ SameOrder v p := by
  have bv : ∀ x ∈ v, x ≤ n := fun _ h => ((mem_box hw).mp (hv.subset h)).2
  have bp : ∀ x ∈ p, x ≤ 4 := fun _ h => ((mem_box hp).mp h).2
  have len : ∀ k l, (compl k l).length = l.length := by simp [compl]
  unfold SameOrder
  simp only [len]
  constructor
  · rintro ⟨h, e⟩
    refine ⟨h, fun i j hi hj => ?_⟩
    have u := e j i hj hi
    rwa [reverse_cmp bv (h.symm ▸ hj) (h.symm ▸ hi), reverse_cmp bp hj hi] at u
  · rintro ⟨h, e⟩
    refine ⟨h, fun i j hi hj => ?_⟩
    rw [reverse_cmp bv (h.symm ▸ hi) (h.symm ▸ hj), reverse_cmp bp hi hj]
    exact e j i hj hi

theorem comp_avoid {n : Nat} {w p : Word} (hw : IsPerm n w) (hp : IsPerm 4 p) :
    Avoid (compl n w) (compl 4 p) ↔ Avoid w p := by
  constructor
  · rintro h ⟨v,hv,hs⟩
    exact h ⟨compl n v, hv.map _, (comp_order hw hp hv).mpr hs⟩
  · rintro h ⟨v,hv,hs⟩
    obtain ⟨z,hz,rfl⟩ := List.sublist_map_iff.mp hv
    exact h ⟨z,hz,(comp_order hw hp hz).mp hs⟩

theorem comp_stat {n x : Nat} {w : Word} (hw : IsPerm n w) (hx : x ≤ n) :
    T (compl n w) (n+1-x) ↔ U w x := by
  constructor
  · rintro ⟨u,y,v,e,h⟩
    obtain ⟨l,r,hw',_,hr⟩ := List.map_eq_append_iff.mp e
    obtain ⟨a,s,rfl,ha,hs⟩ := List.map_eq_cons_iff.mp hr
    obtain ⟨b,t,rfl,hb,_⟩ := List.map_eq_cons_iff.mp hs
    have ba := (mem_box hw (x := a)).mp (by simp [hw'])
    have bb := (mem_box hw (x := b)).mp (by simp [hw'])
    have ea : a = x := by omega
    exact ⟨l,b,t,by rw [hw',ea],by omega⟩
  · rintro ⟨u,y,v,rfl,h⟩
    have by' := (mem_box hw (x := y)).mp (by simp)
    exact ⟨compl n u,n+1-y,compl n v,by simp [compl],by omega⟩
end P8
