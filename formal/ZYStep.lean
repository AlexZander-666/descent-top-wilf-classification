import ZYCut

/-! Lower the priority threshold by one. Pairs involving a high letter can
be checked with any occupant of the same slot. Pairs spanning k use the cut lemma. -/
namespace P8.ZY
variable {d : Bool} {u v w : Word} {k x y z a b i j : Nat}

theorem Match.high (m : Match k w v) (r : Rule d k w) (hx : x ∈ v) (hy : y ∈ v)
    (h : k ≤ x ∨ k ≤ y) (hit : Hit 0 v x y) : cmp d x y := by
  obtain ⟨a,ha,b,hb,e,f,g,_,tx,ty,u⟩ := hit
  have aa := anchor (k := k) ha (by omega)
  have ab := anchor (k := k) hb (by omega)
  have u₁ : ∃ i ∈ w, p w a < p w i ∧ p w i < p w b ∧ (x = i ∨ x < k ∧ i < k) := by
    rcases casesAL hx k with ax|lx
    · exact ⟨x,m.perm.mem_iff.mpr hx,(m.symm.aa aa ax).mp e,
        (m.symm.aa ax ab).mp f,Or.inl rfl⟩
    · obtain ⟨i,hi,ei⟩ := m.bwd lx
      exact ⟨i,hi.1,(m.symm.al aa ei.symm).mp e,(m.symm.la ab lx hi ei.symm).mp f,
        Or.inr ⟨lx.2.1,hi.2.1⟩⟩
  have u₂ : ∃ j ∈ w, p w b < p w j ∧ (y = j ∨ y < k ∧ j < k) := by
    rcases casesAL hy k with ay|ly
    · exact ⟨y,m.perm.mem_iff.mpr hy,(m.symm.aa ab ay).mp g,Or.inl rfl⟩
    · obtain ⟨j,hj,ej⟩ := m.bwd ly
      exact ⟨j,hj.1,(m.symm.al ab ej.symm).mp g,Or.inr ⟨ly.2.1,hj.2.1⟩⟩
  obtain ⟨i,hi,ei,fi,ri⟩ := u₁
  obtain ⟨j,hj,gj,rj⟩ := u₂
  have hh : Hit k w i j := ⟨a,m.perm.mem_iff.mpr ha,b,m.perm.mem_iff.mpr hb,ei,fi,gj,
    by omega,by omega,by omega,u⟩
  have c := (r i hi j hj hh.zero).mpr hh
  cases d <;> simp [cmp] at * <;> omega

theorem Match.prefixHit (m : Match k w v) (hx : x ∈ w) (hy : y ∈ w)
    (h : p w y ≤ p w k) (hit : Hit i w x y) : Hit i v x y := by
  obtain ⟨a,ha,b,hb,e,f,g,t,tx,ty,u⟩ := hit
  have aa := pre (k := k) ha (by omega)
  have ax := pre (k := k) hx (by omega)
  have ab := pre (k := k) hb (by omega)
  exact ⟨a,m.perm.mem_iff.mp ha,b,m.perm.mem_iff.mp hb,(m.aa aa ax).mp e,
    (m.aa ax ab).mp f,(m.aa ab (pre hy h)).mp g,t,tx,ty,u⟩

theorem Match.outerHit (m : Match k w v) (hk : k ∈ w) (cw : Cut d k w)
    (cv : Cut d k v) (hx : x ∈ w) (h : p w x < p w k) (hy : L k w y)
    (hit : Hit i w x y) : Hit i v x y := by
  obtain ⟨a,ha,b,hb,e,f,g,t,tx,ty,u⟩ := hit
  have aa := pre (k := k) ha (by omega)
  have ax := pre hx h.le
  have ak := anchor hk (le_refl k)
  have yv := (m.low _).mp hy
  have ae := (m.aa aa ax).mp e
  have ne : a ≠ k := by rintro rfl; omega
  rcases lt_or_gt_of_ne ne with l|l
  · exact ⟨a,m.perm.mem_iff.mp ha,k,m.perm.mem_iff.mp hk,ae,
      (m.aa ax ak).mp h,yv.2.2,t,tx,ty,l⟩
  · have ab := anchor (k := k) hb (by omega)
    exact ⟨a,m.perm.mem_iff.mp ha,b,m.perm.mem_iff.mp hb,ae,
      (m.aa ax ab).mp f,m.cut hk cw cv ha hb l u (by omega) hy g,t,tx,ty,u⟩

theorem Match.innerHit (m : Match k w v) (sep : Separated k w)
    (hx : L k w x) (hy : L k w y) (es : s k w x = s k w y)
    (hit : Hit i w x y) : Hit i v x y ∧ i + 1 < k := by
  obtain ⟨a,ha,b,hb,e,f,g,t,tx,ty,u⟩ := hit
  obtain ⟨lb,eb⟩ := inside hx hb es f g
  have bep := lb.2.1
  have al : p v a < p v x := by
    rcases casesAL ha k with aa|la
    · have h : p w a ≤ p w k := le_of_not_gt (fun l ↦ by have := aa.bound l; omega)
      have neq : a ≠ k := by omega
      have n := strict ha neq
      have ak := pre (x := k) (k := k) (show k ∈ w from by
        by_contra bad
        have z := List.idxOf_eq_length_iff.mpr bad
        have zz := List.idxOf_lt_length_of_mem hx.1
        have := hx.2.2
        unfold p at *
        omega) (le_refl _)
      exact lt_trans ((m.aa aa ak).mp (by omega)) ((m.low _).mp hx).2.2
    · have es' : s k w a = s k w x := by
        by_contra bad
        exact sep hx lb la eb.symm bad ⟨tx,u⟩
      exact (m.inner la hx es').mp e
  exact ⟨⟨a,m.perm.mem_iff.mp ha,b,m.perm.mem_iff.mp hb,al,
    (m.inner hx lb eb.symm).mp f,(m.inner lb hy (eb.trans es)).mp g,t,tx,ty,u⟩,by omega⟩

theorem Match.step (m : Match (k+1) w v) (hk : k+1 ∈ w) (r : Rule d (k+1) w)
    (arr : Arranged d (k+1) v) : Rule d k v := by
  intro x hx y hy hit
  have xw := m.perm.mem_iff.mpr hx
  have yw := m.perm.mem_iff.mpr hy
  have kv := m.perm.mem_iff.mp hk
  by_cases h : k+1 ≤ x ∨ k+1 ≤ y
  · have h' : Hit k v x y := by
      obtain ⟨a,ha,b,hb,e,f,g,_,tx,ty,u⟩ := hit
      exact ⟨a,ha,b,hb,e,f,g,by omega,tx,ty,u⟩
    exact iff_of_true (m.high r hx hy h hit) h'
  have early : ∀ z ∈ v, z < k+1 → A (k+1) v z → p v z < p v (k+1) := by
    intro z hz l az
    have ne := strict hz (show z ≠ k+1 by omega)
    have : ¬ p v (k+1) < p v z := fun e ↦ az.2 ⟨hz,l,e⟩
    omega
  have lower : Hit (k+1) v x y → Hit k v x y := by
    rintro ⟨a,ha,b,hb,e,f,g,t,tx,ty,u⟩
    exact ⟨a,ha,b,hb,e,f,g,by omega,tx,ty,u⟩
  rcases casesAL hy (k+1) with ay|ly
  · have ty := early y hy (by omega) ay
    have tw := (m.symm.aa ay (anchor kv (le_refl _))).mp ty
    rw [r x xw y yw (m.symm.prefixHit hx hy ty.le hit)]
    refine ⟨fun q ↦ lower (m.prefixHit xw yw tw.le q), ?_⟩
    intro q
    obtain ⟨a,ha,b,hb,e,f,g,t,tx,ty',u⟩ := m.symm.prefixHit hx hy ty.le q
    have ne : a ≠ k+1 := by rintro rfl; omega
    exact ⟨a,ha,b,hb,e,f,g,by omega,tx,ty',u⟩
  rcases casesAL hx (k+1) with ax|lx
  · have tx := early x hx (by omega) ax
    have tw := (m.symm.aa ax (anchor kv (le_refl _))).mp tx
    rw [r x xw y yw (m.symm.outerHit kv arr.cut r.cut hx tx ly hit)]
    refine ⟨fun q ↦ lower (m.outerHit hk r.cut arr.cut xw tw ((m.low _).mpr ly) q), ?_⟩
    intro q
    obtain ⟨a,ha,b,hb,e,f,g,t,tx',ty,u⟩ := m.symm.outerHit kv arr.cut r.cut hx tx ly q
    have ne : a ≠ k+1 := by rintro rfl; omega
    exact ⟨a,ha,b,hb,e,f,g,by omega,tx',ty,u⟩
  · rcases (smono (k+1) hit.order.le).eq_or_lt with es|g
    · have ih := m.symm.innerHit arr.sep lx ly es hit
      rw [r x xw y yw ih.1]
      have l₁ := (m.low _).mpr lx
      have l₂ := (m.low _).mpr ly
      have es' := (m.block l₁ l₂).mpr es
      constructor
      · intro q
        have := (m.innerHit (m.sep arr.sep) l₁ l₂ es' q).2
        omega
      · intro q
        have := (m.symm.innerHit arr.sep lx ly es q).2
        omega
    · exact iff_of_true (arr lx ly g) (lowHit kv lx ly g (by omega))

end P8.ZY
