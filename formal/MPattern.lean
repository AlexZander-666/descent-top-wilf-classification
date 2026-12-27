import Targets

/- The predicates below are directly on the lists in Targets. -/
namespace P8.M
open List

def pat (s : Bool) : Word := if s then rightPattern else leftPattern
def tri (s : Bool) (x y z : Nat) : Prop := if s then y < z ∧ z < x else z < x ∧ x < y
def Good (s : Bool) (w : Word) : Prop := ∀ x y z, tri s x y z → ¬ [x,y,z] <+ w
def Small (N : Nat) (w : Word) : Prop := ∀ x ∈ w, x < N
def Fall (w : Word) : Prop := ∀ y z, y < z → ¬ [y,z] <+ w
def Bound (a b : Word) : Prop := ∀ x ∈ a, ∀ z ∈ b, x ≤ z

variable {s : Bool} {w a b u v : Word} {N x y z d : Nat}

theorem four_order :
    SameOrder [x,y,z,d] (pat s) ↔ tri s x y z ∧ x < d ∧ y < d ∧ z < d := by
  constructor
  · rintro ⟨_,h⟩
    cases s
    · exact ⟨⟨(h 2 0 (by decide) (by decide)).mpr (by decide),
                (h 0 1 (by decide) (by decide)).mpr (by decide)⟩,
        (h 0 3 (by decide) (by decide)).mpr (by decide),
        (h 1 3 (by decide) (by decide)).mpr (by decide),
        (h 2 3 (by decide) (by decide)).mpr (by decide)⟩
    · exact ⟨⟨(h 1 2 (by decide) (by decide)).mpr (by decide),
                (h 2 0 (by decide) (by decide)).mpr (by decide)⟩,
        (h 0 3 (by decide) (by decide)).mpr (by decide),
        (h 1 3 (by decide) (by decide)).mpr (by decide),
        (h 2 3 (by decide) (by decide)).mpr (by decide)⟩
  · rintro ⟨t,h,k,l⟩
    refine ⟨by cases s <;> rfl,fun i j hi hj => ?_⟩
    have len : (pat s).length = 4 := by cases s <;> rfl
    rw [len] at hi hj
    have ix : ∀ k : Nat, k < 4 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases ix i hi with rfl|rfl|rfl|rfl <;> rcases ix j hj with rfl|rfl|rfl|rfl <;>
      cases s <;> simp [pat,leftPattern,rightPattern,tri] at * <;> omega

theorem four : Avoid w (pat s) ↔
    ∀ x y z d, tri s x y z → x < d → y < d → z < d → ¬ [x,y,z,d] <+ w := by
  constructor
  · exact fun h x y z d t i j k sub => h ⟨_,sub,four_order.mpr ⟨t,i,j,k⟩⟩
  · rintro h ⟨v,hv,hp⟩
    have ll : v.length = 4 := hp.1.trans (by cases s <;> rfl)
    match v with
    | [x,y,z,d] =>
      obtain ⟨t,i,j,k⟩ := four_order.mp hp
      exact h x y z d t i j k hv
    | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at ll

theorem Good.sub {u : Word} (h : Good s w) (e : u <+ w) : Good s u :=
  fun x y z t p => h x y z t (p.trans e)

theorem Small.sub {u : Word} (h : Small N w) (e : u <+ w) : Small N u :=
  fun x hx => h x (e.subset hx)

theorem via_max (h : w <+ a ++ N :: b) :
    w <+ a ++ b ∨ ∃ l r, w = l ++ N :: r ∧ l <+ a ∧ r <+ b := by
  obtain ⟨l,r,eq,hl,hr⟩ := sublist_append_iff.mp h
  rcases sublist_cons_iff.mp hr with hr | ⟨u,rfl,hu⟩
  · exact .inl (eq.symm ▸ hl.append hr)
  · exact .inr ⟨_,_,eq,hl,hu⟩

theorem legal (h : Small N (a ++ b)) :
    Avoid (a ++ N::b) (pat s) ↔ Avoid (a ++ b) (pat s) ∧ Good s a := by
  rw [four,four]
  constructor
  · intro ok
    refine ⟨fun x y z d t i j k p => ok _ _ _ _ t i j k (p.middle _),?_⟩
    intro x y z t p
    have sm := (h.sub (sublist_append_left a b)).sub p
    exact ok _ _ _ _ t (sm x (by simp)) (sm y (by simp)) (sm z (by simp))
      (p.append ((nil_sublist b).cons_cons N))
  · rintro ⟨ok,g⟩ x y z d t i j k p
    rcases via_max p with old|⟨l,r,e,pl,pr⟩
    · exact ok _ _ _ _ t i j k old
    have sm := (h.sub (sublist_append_right a b)).sub pr
    rcases cons_eq_append_iff.mp e with ⟨rfl,e⟩|⟨l,rfl,e1⟩
    · cases e
      have := sm d (by simp)
      omega
    rcases cons_eq_append_iff.mp e1 with ⟨rfl,e2⟩|⟨l,rfl,e2⟩
    · cases e2
      have := sm d (by simp)
      omega
    rcases cons_eq_append_iff.mp e2 with ⟨rfl,e3⟩|⟨l,rfl,e3⟩
    · cases e3
      have := sm d (by simp)
      omega
    rcases cons_eq_append_iff.mp e3 with ⟨rfl,e4⟩|⟨l,rfl,e4⟩
    · exact g _ _ _ t pl
    · simp at e4

theorem good_max (h : Small N (a ++ b)) :
    Good s (a ++ N::b) ↔ Good s (a ++ b) ∧ (if s then Fall b else Bound a b) := by
  constructor
  · intro g
    refine ⟨fun x y z t p => g _ _ _ t (p.middle _),?_⟩
    cases s
    · intro x hx z hz
      apply Nat.le_of_not_gt
      intro i
      have j := h x (mem_append_left b hx)
      exact g x N z ⟨i,j⟩ ((singleton_sublist.mpr hx).append
        ((singleton_sublist.mpr hz).cons_cons N))
    · intro y z i e
      have j := h z (mem_append_right a (e.subset (by simp)))
      exact g N y z ⟨i,j⟩ ((e.cons_cons _).trans (sublist_append_right _ _))
  · rintro ⟨g,k⟩ x y z t p
    rcases via_max p with old|⟨l,r,e,pl,pr⟩
    · exact g _ _ _ t old
    have sl := (h.sub (sublist_append_left a b)).sub pl
    have sr := (h.sub (sublist_append_right a b)).sub pr
    rcases cons_eq_append_iff.mp e with ⟨rfl,e0⟩|⟨l,rfl,e1⟩
    · cases e0
      cases s
      · have := sr y (by simp)
        simp [tri] at t
        omega
      · exact k y z t.1 pr
    rcases cons_eq_append_iff.mp e1 with ⟨rfl,e2⟩|⟨l,rfl,e2⟩
    · cases e2
      cases s
      · have := k x (singleton_sublist.mp pl) z (singleton_sublist.mp pr)
        simp [tri] at t
        omega
      · have := sr z (by simp)
        simp [tri] at t
        omega
    rcases cons_eq_append_iff.mp e2 with ⟨rfl,e3⟩|⟨l,rfl,e3⟩
    · cases e3
      have := sl x (by simp)
      cases s <;> simp [tri] at t <;> omega
    · simp at e3

theorem good_end (h : Small N a) : Good s (a ++ [N]) ↔ Good s a := by
  have ha : Small N (a ++ []) := by simpa using h
  rw [good_max ha]
  cases s <;> simp [Fall,Bound]

theorem bound_local (g : Good false (a ++ y::b)) (nd : (a ++ y::b).Nodup) :
    Bound a (y::b) ↔ ∀ x ∈ a, x < y := by
  have ne : ∀ x ∈ a, x ≠ y :=
    fun x hx => (nodup_append.mp nd).2.2 x hx y (by simp)
  constructor
  · intro h x hx
    exact Nat.lt_of_le_of_ne (h x hx y (by simp)) (ne x hx)
  · intro h x hx z hz
    have i := h x hx
    rcases mem_cons.mp hz with rfl|mz
    · omega
    · apply Nat.le_of_not_gt
      intro j
      exact g x y z ⟨j,i⟩ ((singleton_sublist.mpr hx).append
        ((singleton_sublist.mpr mz).cons_cons y))

theorem fall_snoc (f : Fall (a ++ [x])) :
    Fall ((a ++ [x]) ++ [y]) ↔ ¬ x < y := by
  constructor
  · intro ok i
    exact ok x y i ((singleton_sublist.mpr (mem_append_right a (by simp :
      x ∈ [x]))).append (Sublist.refl [y]))
  · intro h u v i p
    rcases sublist_append_iff.mp p with ⟨l,r,e,pl,pr⟩
    rcases cons_eq_append_iff.mp e with ⟨rfl,rfl⟩|⟨l,rfl,e1⟩
    · have := pr.length_le
      simp at this
    rcases cons_eq_append_iff.mp e1 with ⟨rfl,rfl⟩|⟨l,rfl,e2⟩
    · have : v = y := by simpa using singleton_sublist.mp pr
      subst v
      rcases mem_append.mp (singleton_sublist.mp pl) with mu|mu
      · exact f u x (by omega) ((singleton_sublist.mpr mu).append (Sublist.refl _))
      · simp at mu
        omega
    · have : l = [] ∧ r = [] := by simpa using e2.symm
      rw [this.1] at pl
      exact f u v i pl

end P8.M
