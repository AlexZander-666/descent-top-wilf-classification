import ZZCore

namespace P8.ZZ
open List

def pat : Bool → Word
  | false => [3,4,1,2]
  | true => [3,4,2,1]

def Hind (d : Bool) (x : Nat) (w : Word) : Prop :=
  ∀ y a b, x < y → a < x → b < x → Bad d a b → ¬ [y,a,b] <+ w

def Clear (d : Bool) (w : Word) : Prop :=
  ∀ x y a b, x < y → a < x → b < x → Bad d a b → ¬ [x,y,a,b] <+ w

variable {d : Bool} {x y a b n : Nat} {w v : Word}

theorem site_end : Site d x w [] ↔ Hind d x w := by
  induction w with
  | nil => simp [Site, Low, Hind]
  | cons z w ih =>
    rw [Site, append_nil]
    split
    next lt =>
      constructor
      · intro h y a b _ ha hb e p
        rcases sublist_cons_iff.mp p with s | ⟨t,eq,s⟩
        · exact h a b ha hb e (((Sublist.refl _).cons y).trans s)
        · cases eq
          exact h a b ha hb e s
      · intro h a b ha hb e s
        exact h z a b lt ha hb e (s.cons_cons _)
    next ge =>
      rw [ih]
      constructor
      · intro h y a b hy ha hb e p
        rcases sublist_cons_iff.mp p with s | ⟨t,eq,_⟩
        · exact h y a b hy ha hb e s
        · cases eq
          contradiction
      · exact fun h y a b hy ha hb e s ↦ h y a b hy ha hb e (s.cons _)

theorem clear_good : Good d w [] ↔ Clear d w := by
  induction w with
  | nil => simp [Good, Clear]
  | cons z w ih =>
    rw [Good, site_end, ih]
    constructor
    · rintro ⟨h,t⟩ x y a b hy ha hb e p
      rcases sublist_cons_iff.mp p with s | ⟨u,eq,s⟩
      · exact t x y a b hy ha hb e s
      · cases eq
        exact h y a b hy ha hb e s
    · intro h
      exact ⟨fun y a b hy ha hb e s ↦ h _ y a b hy ha hb e (s.cons_cons _),
        fun x y a b hy ha hb e s ↦ h x y a b hy ha hb e (s.cons _)⟩

theorem order_pat :
    SameOrder [x,y,a,b] (pat d) ↔ x < y ∧ a < x ∧ b < x ∧ Bad d a b := by
  constructor
  · rintro ⟨_,h⟩
    cases d
    · exact ⟨(h 0 1 (by decide) (by decide)).mpr (by decide),
             (h 2 0 (by decide) (by decide)).mpr (by decide),
             (h 3 0 (by decide) (by decide)).mpr (by decide),
             (h 2 3 (by decide) (by decide)).mpr (by decide)⟩
    · exact ⟨(h 0 1 (by decide) (by decide)).mpr (by decide),
             (h 2 0 (by decide) (by decide)).mpr (by decide),
             (h 3 0 (by decide) (by decide)).mpr (by decide),
             (h 3 2 (by decide) (by decide)).mpr (by decide)⟩
  · rintro ⟨h,k,l,r⟩
    refine ⟨by cases d <;> rfl, fun i j hi hj ↦ ?_⟩
    have len : (pat d).length = 4 := by cases d <;> rfl
    rw [len] at hi hj
    have four : ∀ i : Nat, i < 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases four _ hi with rfl|rfl|rfl|rfl <;> rcases four _ hj with rfl|rfl|rfl|rfl <;>
      cases d <;> simp [pat, Bad] at * <;> omega

theorem clear_avoid : Clear d w ↔ Avoid w (pat d) := by
  constructor
  · rintro h ⟨v,s,g⟩
    have hv : v.length = 4 := g.1.trans (by cases d <;> rfl)
    match v with
    | x :: y :: a :: b :: [] =>
      obtain ⟨hy,ha,hb,e⟩ := order_pat.mp g
      exact h x y a b hy ha hb e s
    | [] | [_] | [_,_] | [_,_,_] | _ :: _ :: _ :: _ :: _ :: _ => simp at hv
  · exact fun h x y a b hy ha hb e p ↦ h ⟨_,p,order_pat.mpr ⟨hy,ha,hb,e⟩⟩

theorem rev_order {p : Word} (h : SameOrder v p) : SameOrder v.reverse p.reverse := by
  refine ⟨by simp [h.1], ?_⟩
  intro i j hi hj
  rw [length_reverse] at hi hj
  have hi' : i < v.length := by rwa [h.1]
  have hj' : j < v.length := by rwa [h.1]
  rw [getElem?_reverse hi', getElem?_reverse hj', getElem?_reverse hi, getElem?_reverse hj, h.1]
  exact h.2 _ _ (by omega) (by omega)

theorem rev_avoid {p : Word} (h : Avoid w p) : Avoid w.reverse p.reverse := by
  rintro ⟨v,s,e⟩
  have s' := s.reverse
  have e' := rev_order e
  rw [reverse_reverse] at s' e'
  exact h ⟨_,s',e'⟩

theorem rev_perm (h : IsPerm n w) : IsPerm n w.reverse := (reverse_perm w).trans h

theorem one_valid (h : IsPerm n w) (e : w ≠ []) :
    Valid d n [w] [] ↔ Avoid w (pat d) := by
  simp [Valid, h, e, Free, clear_good, clear_avoid, show Mono d [] by simp [Mono]]

end P8.ZZ
