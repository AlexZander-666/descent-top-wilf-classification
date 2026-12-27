import Inversion
/-! Recombine exact fibers, including the empty word. -/
namespace P8

theorem suffix_unique {w a b c d : Word} {x : Nat} (nd : w.Nodup)
    (e : w = a ++ x :: b) (f : w = c ++ x :: d) : b = d := by
  have aux : ∀ (l r : Word), (x :: l).Nodup → (∃ u, x :: l = u ++ x :: r) → l = r := by
    rintro l r h ⟨u,hu⟩
    cases u with
    | nil => simpa using hu
    | cons y ys =>
      have k := (List.cons.inj hu).2
      exact False.elim (h.notMem (by rw [k]; simp))
  rcases List.append_eq_append_iff.mp (e.symm.trans f) with ⟨u,_,h⟩|⟨u,_,h⟩
  · exact aux b d (List.nodup_append.mp (e ▸ nd : (a ++ x :: b).Nodup)).2.1 ⟨u,h⟩
  · exact (aux d b (List.nodup_append.mp (f ▸ nd : (c ++ x :: d).Nodup)).2.1 ⟨u,h⟩).symm

theorem ascent_rule {w : Word} {n x : Nat} (hw : IsPerm n w) :
    U w x ↔ (1 ≤ x ∧ x ≤ n) ∧ ¬ Last w x ∧ ¬ T w x := by
  have nd := hw.nodup_iff.mpr (List.nodup_range' 1)
  constructor
  · rintro ⟨a,y,b,e,lt⟩
    refine ⟨(mem_box hw).mp (by simp [e]),?_,?_⟩
    · intro h
      obtain ⟨c,f⟩ := List.getLast?_eq_some_iff.mp h
      have k := suffix_unique nd e f
      contradiction
    · rintro ⟨c,z,d,f,gt⟩
      have := (List.cons.inj (suffix_unique nd e f)).1
      omega
  · rintro ⟨box,last,top⟩
    obtain ⟨a,r,e⟩ := List.mem_iff_append.mp ((mem_box hw).mpr box)
    cases r with
    | nil => exact False.elim (last (List.getLast?_eq_some_iff.mpr ⟨a,e⟩))
    | cons y b =>
      have h := (List.nodup_append.mp (e ▸ nd : (a ++ x :: y :: b).Nodup)).2.1.notMem
      have ne : x ≠ y := fun z => h (by simp [z])
      exact ⟨a,y,b,e,by
        have g : ¬ y < x := fun l => top ⟨a,y,b,e,l⟩
        omega⟩

def stats (w : Word) := (T w,w.getLast?)

theorem same_stats (h : JointTarget) (n : Nat) (k : Labels × Option Nat) :
    balanced n (fun w => stats w = k) := by
  classical
  rcases k with ⟨S,_|r⟩
  · by_cases z : n = 0
    · subst n
      have av : ∀ w, IsPerm 0 w → (Avoid w leftPattern ↔ Avoid w rightPattern) := by
        intro w hw
        have ew : w = [] := List.Perm.eq_nil hw
        subst w
        simp [Avoid,SameOrder,leftPattern,rightPattern]
      apply asEquip
      apply Equiv.subtypeEquivRight
      exact fun w => and_congr_right (fun hw => and_congr (av w hw) Iff.rfl)
    · apply vacuous
      intro w hw e
      have ew := List.getLast?_eq_none_iff.mp (congrArg Prod.snd e : w.getLast? = none)
      have hl := hw.length_eq
      simp [ew] at hl
      exact z hl.symm
  · by_cases b : InBox n S ∧ 1 ≤ r ∧ r ≤ n
    · apply reshape (P := fun w => (∀ x, T w x ↔ S x) ∧ Last w r)
        (h n S r b.1 b.2.1 b.2.2)
      intro w _
      constructor
      · rintro ⟨e,f⟩
        exact Prod.ext (funext fun x => propext (e x)) f
      · intro e
        exact ⟨fun x => Iff.of_eq (congrFun (congrArg Prod.fst e : T w = S) x),
          congrArg Prod.snd e⟩
    · apply vacuous
      intro w hw e
      apply b
      have et : T w = S := congrArg Prod.fst e
      have el : Last w r := congrArg Prod.snd e
      obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp el
      exact ⟨fun x hx => (mem_box hw).mp (top_mem (x := x) (by rwa [et])),
        (mem_box hw).mp (by simp [hl])⟩

theorem recombine (h : JointTarget) {n : Nat} (P : Word → Prop)
    (dep : ∀ w v, IsPerm n w → IsPerm n v → stats w = stats v → (P w ↔ P v)) :
    balanced n P := by
  classical
  apply asEquip
  apply Equiv.ofFiberEquiv (f := fun w : Fiber n leftPattern P => stats w.val)
    (g := fun w : Fiber n rightPattern P => stats w.val)
  intro k
  apply asEquiv
  apply eq_trans (split_fiber n _ P (fun w => stats w = k))
  refine eq_trans ?_ (eq_sym (split_fiber n _ P (fun w => stats w = k)))
  by_cases ex : ∃ w, IsPerm n w ∧ P w ∧ stats w = k
  · obtain ⟨w,hw,p,e⟩ := ex
    apply reshape (same_stats h n k)
    exact fun v hv => ⟨fun f => ⟨(dep w v hw hv (e.trans f.symm)).mp p,f⟩,And.right⟩
  · exact vacuous fun w hw p => ex ⟨w,hw,p⟩

theorem marginals (h : JointTarget) : MarginalsTarget := by
  constructor
  · intro n S _
    apply recombine h
    intro w v _ _ e
    rw [show T w = T v from congrArg Prod.fst e]
  · intro n S _
    apply recombine h
    intro w v hw hv e
    have et : T w = T v := congrArg Prod.fst e
    have el : w.getLast? = v.getLast? := congrArg Prod.snd e
    simp only [ascent_rule hw,ascent_rule hv,Last,et,el]

theorem joint_TU (h : JointTarget) (n : Nat) (S R : Labels) :
    balanced n (fun w => (∀ x, T w x ↔ S x) ∧ (∀ x, U w x ↔ R x)) := by
  apply recombine h
  intro w v hw hv e
  have et : T w = T v := congrArg Prod.fst e
  have el : w.getLast? = v.getLast? := congrArg Prod.snd e
  simp only [ascent_rule hw,ascent_rule hv,Last,et,el]

theorem reduction (m : MarkedTarget) (z : ZhangZhaoTarget) (y : ZhouZangYanTarget)
    (s : SeparationTarget) : ClassificationTarget :=
  classification_of_inputs (marginals (joint_of_marked m)) z y s
end P8
