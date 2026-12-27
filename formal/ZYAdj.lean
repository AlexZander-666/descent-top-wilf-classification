import ZYBase

/-! Adjacency and the three set statistics required for reflection. -/
namespace P8.ZY
variable {d : Bool} {u v w : Word} {k x y z a b i j : Nat}

def Edge (w : Word) (x y : Nat) : Prop := ∃ l r : Word, w = l ++ x :: y :: r
def InStat (d : Bool) (w : Word) (y : Nat) :=
  ∃ x, Edge w x y ∧ if d then x < y else y < x

structure Next (w : Word) (x y : Nat) : Prop where
  left : x ∈ w
  right : y ∈ w
  step : p w x + 1 = p w y

theorem Next.lt (n : Next w x y) : p w x < p w y := by have := n.step; omega

theorem nextIff (hw : w.Nodup) : Next w x y ↔ Edge w x y := by
  constructor
  · rintro ⟨hx,hy,e⟩
    have ax := List.idxOf_lt_length_of_mem hx
    have ay := List.idxOf_lt_length_of_mem hy
    refine ⟨w.take (p w x),w.drop (p w y + 1),?_⟩
    have h := (List.take_append_drop (p w x) w).symm
    unfold p at *
    rw [List.drop_eq_getElem_cons ax, e, List.drop_eq_getElem_cons ay,
      List.getElem_idxOf, List.getElem_idxOf] at h
    exact h
  · rintro ⟨l,r,rfl⟩
    have i : l.length < (l ++ x :: y :: r).length := by simp
    have j : l.length+1 < (l ++ x :: y :: r).length := by simp
    have e := hw.idxOf_getElem _ i
    have f := hw.idxOf_getElem _ j
    rw [List.getElem_append_right (le_refl _)] at e
    rw [List.getElem_append_right (by omega)] at f
    simp at e f
    exact ⟨by simp,by simp,by unfold p; omega⟩

theorem nextMake (hw : w.Nodup) (hx : x ∈ w) (hy : y ∈ w) (h : p w x < p w y)
    (none : ∀ z ∈ w, p w x < p w z → p w z < p w y → False) : Next w x y := by
  refine ⟨hx,hy,?_⟩
  by_contra e
  have l : p w x + 1 < w.length := by
    have ay : p w y < w.length := List.idxOf_lt_length_of_mem hy
    omega
  have eq : p w w[p w x + 1] = p w x + 1 := hw.idxOf_getElem _ l
  exact none _ (List.getElem_mem l) (by rw [eq]; omega) (by rw [eq]; omega)

theorem nextR (hw : w.Nodup) (hx : x ∈ w) (hy : y ∈ w) (h : p w x < p w y) :
    ∃ z, Next w x z := by
  have ay : p w y < w.length := List.idxOf_lt_length_of_mem hy
  have l : p w x + 1 < w.length := by omega
  exact ⟨_,hx,List.getElem_mem l,(hw.idxOf_getElem _ l).symm⟩

theorem nextL (hw : w.Nodup) (hy : y ∈ w) (h : p w x < p w y) :
    ∃ z, Next w z y := by
  have ay : p w y < w.length := List.idxOf_lt_length_of_mem hy
  have l : p w y - 1 < w.length := by omega
  exact ⟨_,List.getElem_mem l,hy,by rw [p,hw.idxOf_getElem]; omega⟩

theorem Next.rEq (n : Next w x y) (q : Next w x z) : y = z :=
  (List.idxOf_inj n.right).mp (n.step.symm.trans q.step)
theorem Next.lEq (n : Next w x y) (q : Next w z y) : x = z :=
  (List.idxOf_inj n.left).mp (Nat.succ.inj (n.step.trans q.step.symm))

theorem Next.al (n : Next w x y) (ax : A k w x) (ly : L k w y) : y < x := by
  have h := n.step
  have e := ly.2.2
  have l := ly.2.1
  by_cases u : k = x
  · omega
  have := strict n.left (Ne.symm u)
  have := ax.bound (by omega)
  omega

theorem Next.la (n : Next w x y) (lx : L k w x) (ay : A k w y) : x < y :=
  lt_trans lx.2.1 (ay.bound (lt_trans lx.2.2 n.lt))

theorem Match.nextAA (m : Match k w v) (hv : v.Nodup)
    (ax : A k w x) (ay : A k w y) (n : Next w x y) : Next v x y := by
  apply nextMake hv (m.perm.mem_iff.mp n.left) (m.perm.mem_iff.mp n.right) ((m.aa ax ay).mp n.lt)
  intro z hz l g
  have t := n.step
  rcases casesAL hz k with az|lz
  · have a := (m.aa ax ((m.anc _).mpr az)).mpr l
    have b := (m.aa ((m.anc _).mpr az) ay).mpr g
    omega
  · obtain ⟨a,ha,e⟩ := m.bwd lz
    have u := (m.al ax e).mpr l
    have b := (m.la ay ha lz e).mpr g
    omega

theorem Match.nextLL (m : Match k w v) (hv : v.Nodup)
    (lx : L k w x) (ly : L k w y) (n : Next w x y) : Next v x y := by
  have t := n.step
  have e : s k w x = s k w y := by
    rcases (smono k n.lt.le).eq_or_lt with e|g
    · exact e
    · obtain ⟨a,_,l,h⟩ := gap lx g
      omega
  have xv := (m.low _).mp lx
  have yv := (m.low _).mp ly
  apply nextMake hv xv.1 yv.1 ((m.inner lx ly e).mp n.lt)
  intro z hz l g
  obtain ⟨lz,ez⟩ := inside xv hz ((m.block lx ly).mp e) l g
  have zw := (m.low _).mpr lz
  have f := (m.block zw lx).mpr ez
  have a := (m.inner lx zw f.symm).mpr l
  have b := (m.inner zw ly (f.trans e)).mpr g
  omega

theorem Match.nextAL (m : Match k w v) (hw : w.Nodup) (hv : v.Nodup)
    (ax : A k w x) (ly : L k w y) (n : Next w x y) :
    ∃ z, Next v x z ∧ L k v z := by
  obtain ⟨b,hb,e⟩ := m.fwd ly
  obtain ⟨z,nz⟩ := nextR hv (m.perm.mem_iff.mp n.left) hb.1 ((m.al ax e.symm).mp n.lt)
  rcases casesAL nz.right k with az|lz
  · have f := n.rEq (m.symm.nextAA hw ((m.anc _).mp ax) az nz)
    exact False.elim (az.2 (f ▸ (m.low _).mp ly))
  · exact ⟨z,nz,lz⟩

theorem Match.nextLA (m : Match k w v) (hw : w.Nodup) (hv : v.Nodup)
    (lx : L k w x) (ay : A k w y) (n : Next w x y) :
    ∃ z, Next v z y ∧ L k v z := by
  obtain ⟨b,hb,e⟩ := m.fwd lx
  obtain ⟨z,nz⟩ := nextL hv (m.perm.mem_iff.mp n.right) ((m.la ay lx hb e.symm).mp n.lt)
  rcases casesAL nz.left k with az|lz
  · have f := n.lEq (m.symm.nextAA hw az ((m.anc _).mp ay) nz)
    exact False.elim (az.2 (f ▸ (m.low _).mp lx))
  · exact ⟨z,nz,lz⟩

theorem Match.top (m : Match k w v) (hw : w.Nodup) (h : T w x) : T v x := by
  obtain ⟨l,y,r,e,t⟩ := h
  have hv := m.perm.nodup_iff.mp hw
  have n := (nextIff hw).mpr (show Edge w x y from ⟨l,r,e⟩)
  suffices ∃ z, Next v x z ∧ z < x by
    obtain ⟨z,nz,tz⟩ := this
    obtain ⟨l,r,e⟩ := (nextIff hv).mp nz
    exact ⟨l,z,r,e,tz⟩
  rcases casesAL n.left k with ax|lx <;> rcases casesAL n.right k with ay|ly
  · exact ⟨y,m.nextAA hv ax ay n,t⟩
  · obtain ⟨z,nz,lz⟩ := m.nextAL hw hv ax ly n
    exact ⟨z,nz,nz.al ((m.anc _).mp ax) lz⟩
  · exact False.elim (not_lt_of_ge t.le (n.la lx ay))
  · exact ⟨y,m.nextLL hv lx ly n,t⟩

theorem Match.inStat (m : Match k w v) (hw : w.Nodup) (h : InStat d w y) : InStat d v y := by
  obtain ⟨x,e,t⟩ := h
  have hv := m.perm.nodup_iff.mp hw
  have n := (nextIff hw).mpr e
  rcases casesAL n.left k with ax|lx <;> rcases casesAL n.right k with ay|ly
  · exact ⟨x,(nextIff hv).mp (m.nextAA hv ax ay n),t⟩
  · have yv := (m.low _).mp ly
    obtain ⟨z,nz⟩ := nextL hv yv.1 yv.2.2
    rcases casesAL nz.left k with az|lz
    · have a := n.al ax ly
      have b := nz.al az yv
      refine ⟨z,(nextIff hv).mp nz,?_⟩
      cases d <;> simp at t ⊢ <;> omega
    · have f := n.lEq (m.symm.nextLL hw lz yv nz)
      exact False.elim (ax.2 (f.symm ▸ (m.low _).mpr lz))
  · obtain ⟨z,nz,lz⟩ := m.nextLA hw hv lx ay n
    have a := n.la lx ay
    have b := nz.la lz ((m.anc _).mp ay)
    refine ⟨z,(nextIff hv).mp nz,?_⟩
    cases d <;> simp at t ⊢ <;> omega
  · exact ⟨x,(nextIff hv).mp (m.nextLL hv lx ly n),t⟩

end P8.ZY
