import ZYBase

/-! A mixed avoidance rule. A witness above the current threshold takes
precedence over any witness at or below it. -/
namespace P8.ZY
variable {d : Bool} {u v w : Word} {k x y z a b i j : Nat}

def cmp (d : Bool) (x y : Nat) := if d then x < y else y < x
def score (d : Bool) (k x : Nat) := if d then x else k-x
theorem score_lt (hx : x < k) (hy : y < k) :
    score d k x < score d k y ↔ cmp d x y := by
  cases d <;> simp [score,cmp]; omega
theorem asym (h : cmp d x y) : ¬ cmp d y x := by
  cases d <;> simp [cmp] at * <;> omega
theorem cmpFlip (h : x ≠ y) : cmp (!d) x y ↔ ¬ cmp d x y := by
  cases d <;> simp [cmp] <;> omega
theorem reverseCmp (h : x ≠ y) : cmp d y x ↔ ¬ cmp d x y := by
  cases d <;> simp [cmp] <;> omega

def Hit (k : Nat) (w : Word) (x y : Nat) :=
  ∃ a ∈ w, ∃ b ∈ w, p w a < p w x ∧ p w x < p w b ∧ p w b < p w y ∧
    k < a ∧ x < a ∧ y < a ∧ a < b

def Rule (d : Bool) (k : Nat) (w : Word) :=
  ∀ x ∈ w, ∀ y ∈ w, Hit 0 w x y → (cmp d x y ↔ Hit k w x y)

def Shadow (k : Nat) (w : Word) (i j : Nat) :=
  ∃ a ∈ w, ∃ b ∈ w, k < a ∧ a < b ∧ s k w a < i ∧ i ≤ s k w b ∧ s k w b < j

theorem Hit.order (h : Hit k w x y) : p w x < p w y := by
  obtain ⟨_,_,_,_,_,e,f,_⟩ := h
  exact lt_trans e f

theorem Hit.zero (h : Hit k w x y) : Hit 0 w x y := by
  obtain ⟨a,ha,b,hb,e,f,g,_,u,v,i⟩ := h
  exact ⟨a,ha,b,hb,e,f,g,by omega,u,v,i⟩

theorem hitShadow (hx : L k w x) (hy : L k w y) :
    Hit k w x y ↔ Shadow k w (s k w x) (s k w y) := by
  have lx := hx.2.1
  have ly := hy.2.1
  constructor
  · rintro ⟨a,ha,b,hb,e,f,g,t,_,_,u⟩
    have ab := anchor (k := k) hb (by omega)
    exact ⟨a,ha,b,hb,t,u,(beforeA (anchor ha t.le)).mp e,
      (afterL ab hx).mp f,(beforeA ab).mp g⟩
  · rintro ⟨a,ha,b,hb,t,u,e,f,g⟩
    have ab := anchor (k := k) hb (by omega)
    exact ⟨a,ha,b,hb,slt e,(afterL ab hx).mpr f,slt g,t,by omega,by omega,u⟩

theorem lowHit (hk : k ∈ w) (hx : L k w x) (hy : L k w y) (lt : s k w x < s k w y)
    (ht : i < k) : Hit i w x y := by
  obtain ⟨b,hb,f,g⟩ := gap hx lt
  exact ⟨k,hk,b,hb.1,hx.2.2,f,g,ht,hx.2.1,hy.2.1,hb.bound (lt_trans hx.2.2 f)⟩

theorem Rule.sign (r : Rule d k w) (hk : k ∈ w) (hx : L k w x) (hy : L k w y)
    (lt : s k w x < s k w y) :
    cmp d x y ↔ Shadow k w (s k w x) (s k w y) :=
  (r x hx.1 y hy.1 (lowHit hk hx hy lt (by have := hx.2.1; omega))).trans (hitShadow hx hy)

theorem Rule.uniform (r : Rule d k w) (hk : k ∈ w) (hx : L k w x) (hy : L k w y)
    (ha : L k w a) (hb : L k w b) (e : s k w x = s k w a)
    (f : s k w y = s k w b) (ne : s k w x ≠ s k w y) :
    cmp d x y ↔ cmp d a b := by
  rcases lt_or_gt_of_ne ne with g|g
  · rw [r.sign hk hx hy g, r.sign hk ha hb (by omega), e,f]
  · have n₁ : y ≠ x := by rintro rfl; omega
    have n₂ : b ≠ a := by rintro rfl; omega
    rw [reverseCmp n₁, reverseCmp n₂, r.sign hk hy hx g,
      r.sign hk hb ha (by omega),e,f]

theorem Match.shadow (m : Match k w v) (h : Shadow k w i j) : Shadow k v i j := by
  obtain ⟨a,ha,b,hb,t,u,e,f,g⟩ := h
  have ea := m.fixed (anchor ha t.le)
  have eb := m.fixed (anchor (k := k) hb (by omega))
  exact ⟨a,m.perm.mem_iff.mp ha,b,m.perm.mem_iff.mp hb,t,u,by omega,by omega,by omega⟩

theorem Match.sign (m : Match k w v) (hk : k ∈ w) (rw : Rule d k w) (rv : Rule d k v)
    (hx : L k w x) (hy : L k w y) (ha : L k v a) (hb : L k v b)
    (e : s k w x = s k v a) (f : s k w y = s k v b) (g : s k w x < s k w y) :
    cmp d x y ↔ cmp d a b := by
  rw [rw.sign hk hx hy g, rv.sign (m.perm.mem_iff.mp hk) ha hb (by omega),e,f]
  exact ⟨m.shadow,m.symm.shadow⟩

/-- A slot's original occupants are determined by the mixed rule. -/
theorem Match.rigid (m : Match k w v) (hk : k ∈ w) (rw : Rule d k w) (rv : Rule d k v)
    (hx : L k w x) : s k w x = s k v x := by
  classical
  by_contra hn
  let D := w.toFinset.filter (fun a ↦ L k w a ∧ s k w a ≠ s k v a)
  have mem : ∀ a, a ∈ D ↔ L k w a ∧ s k w a ≠ s k v a := by
    intro a
    simp only [D, Finset.mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun h ↦ ⟨h.1.1,h⟩⟩
  obtain ⟨t,ht,least⟩ := Finset.exists_min_image D (score d k) ⟨x,(mem x).mpr ⟨hx,hn⟩⟩
  obtain ⟨lt,ne⟩ := (mem t).mp ht
  have tv := (m.low t).mp lt
  obtain ⟨a,ha,ea⟩ := m.fwd lt
  obtain ⟨b,hb,eb⟩ := m.bwd tv
  have aw := (m.low a).mpr ha
  have bv := (m.low b).mp hb
  have na : s k w a ≠ s k v a := by
    intro h
    have := (m.block aw lt).mp (h.trans ea)
    omega
  have nb : s k w b ≠ s k v b := by
    intro h
    have := (m.block hb lt).mpr (h.symm.trans eb)
    omega
  have ca : ¬ cmp d a t := fun h ↦
    (not_lt_of_ge (least a ((mem a).mpr ⟨aw,na⟩))) ((score_lt ha.2.1 lt.2.1).mpr h)
  have cb : ¬ cmp d b t := fun h ↦
    (not_lt_of_ge (least b ((mem b).mpr ⟨hb,nb⟩))) ((score_lt hb.2.1 lt.2.1).mpr h)
  rcases lt_or_gt_of_ne ne with g|g
  · have h := m.sign hk rw rv lt hb ha tv ea.symm eb (by omega)
    exact ca (h.mp ((reverseCmp (by rintro rfl; omega : b ≠ t)).mpr cb))
  · have h := m.sign hk rw rv hb lt tv ha eb ea.symm (by omega)
    exact cb (h.mpr ((reverseCmp (by rintro rfl; omega : a ≠ t)).mpr ca))

theorem Match.unique (m : Match k w v) (hw : w.Nodup) (hk : k ∈ w)
    (rw : Rule d k w) (rv : Rule d k v) : w = v := by
  apply byOrder hw (m.perm.nodup_iff.mp hw) m.perm
  intro x hx y hy h
  rcases casesAL hx k with a|lx <;> rcases casesAL hy k with b|ly
  · exact (m.aa a b).mp h
  · exact (m.al a (m.rigid hk rw rv ly)).mp h
  · exact (m.la b lx ((m.low _).mp lx) (m.rigid hk rw rv lx)).mp h
  · rcases (smono k h.le).eq_or_lt with e|g
    · exact (m.inner lx ly e).mp h
    · exact slt (by rw [← m.rigid hk rw rv lx, ← m.rigid hk rw rv ly]; exact g :
        s k v x < s k v y)

end P8.ZY
