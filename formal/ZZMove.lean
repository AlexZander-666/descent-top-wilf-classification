import ZZValid

/-! The two flags in a free move are in right/left order for 3412 and in
    left/right order for 3421. Forced moves peel the first or last letter. -/
namespace P8.ZZ
open List

inductive Action where
  | cut (i j : Nat) (a b : Bool)
  | edge (a : Bool)

def cutTag (d : Bool) (P Q : Blocks) (l r : Word) : Action :=
  .cut P.length Q.length (if d then l.isEmpty else r.isEmpty)
    (if d then r.isEmpty else l.isEmpty)

inductive Move (n : Nat) : Bool → Blocks → Blocks → Action → Blocks → Blocks → Prop where
  | cut (d : Bool) (P Q G : Blocks) (l r : Word) :
      Move n d (P ++ (l ++ (n+1) :: r) :: Q) G (cutTag d P Q l r)
        (P ++ pack l ++ pack r) (Q ++ G)
  | first (F G : Blocks) (r : Word) :
      Move n false F (((n+1) :: r) :: G) (.edge r.isEmpty) F (pack r ++ G)
  | last (F G : Blocks) (r : Word) :
      Move n true F (G ++ [r ++ [n+1]]) (.edge r.isEmpty) F (G ++ pack r)

variable {d b : Bool} {n m x : Nat} {w l r : Word} {P Q F G L R : Blocks} {a : Action}

theorem Move.valid (h : Move n d F G a L R) :
    Valid d (n+1) F G ↔ Valid d n L R := by
  cases h with
  | cut => exact valid_free
  | first => exact valid_first
  | last => exact valid_last

theorem cut_at (h : m ∈ F.flatten) :
    ∃ P Q l r, F = P ++ (l ++ m :: r) :: Q := by
  obtain ⟨v,hv,e⟩ := mem_flatten.mp h
  obtain ⟨P,Q,rfl⟩ := mem_iff_append.mp hv
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp e
  exact ⟨_,_,_,_,rfl⟩

theorem full_flat (e : Full F) (h : F.flatten = []) : F = [] := by
  cases F with
  | nil => rfl
  | cons w z =>
    simp only [flatten_cons, append_eq_nil_iff] at h
    exact ((full_cons.mp e).1 h.1).elim

theorem leftmost {u v : Word} (h : Mono false (u ++ m :: v)) (e : Small m u) : u = [] := by
  cases u with
  | nil => rfl
  | cons z u =>
    exact (h z m (small_cons.mp e).1
      ((singleton_sublist.mpr (by simp : m ∈ u ++ m :: v)).cons_cons z)).elim

theorem rightmost {u v : Word} (h : Mono true (u ++ m :: v)) (e : Small m v) : v = [] := by
  cases v with
  | nil => rfl
  | cons z v =>
    have p : [m,z] <+ m :: z :: v :=
      (singleton_sublist.mpr (by simp : z ∈ z :: v)).cons_cons m
    exact (h m z (small_cons.mp e).1 (p.trans (sublist_append_right _ _))).elim

theorem decompose (h : Valid d (n+1) F G) :
    ∃ a L R, Move n d F G a L R := by
  have p := (mem_box (x := n+1) h.1).mpr (by omega)
  rcases mem_append.mp p with e|e
  · obtain ⟨P,Q,l,r,rfl⟩ := cut_at e
    exact ⟨_,_,_,.cut _ _ _ _ _ _⟩
  obtain ⟨P,Q,l,r,rfl⟩ := cut_at e
  obtain ⟨hp,_,hg,_,hm⟩ := h
  have hf := (full_append.mp hg).1
  have ht := (full_cons.mp (full_append.mp hg).2).2
  have w : (P ++ (l ++ (n+1) :: r) :: Q).flatten =
      (P.flatten ++ l) ++ (n+1) :: (r ++ Q.flatten) := by simp
  rw [w] at hp hm
  rw [← append_assoc,perm_del] at hp
  obtain ⟨h₁,h₂⟩ := small_append.mp (perm_small hp)
  cases d with
  | false =>
    obtain ⟨s,t⟩ := append_eq_nil_iff.mp (leftmost hm (small_append.mp h₁).2)
    have := full_flat hf s
    subst P l
    exact ⟨_,_,_,.first _ _ _⟩
  | true =>
    obtain ⟨s,t⟩ := append_eq_nil_iff.mp (rightmost hm h₂)
    have := full_flat ht t
    subst Q r
    exact ⟨_,_,_,.last _ _ _⟩

def Adds (d b : Bool) : Action → Prop
  | .cut _ _ a c => (if d = b then a else c) = false
  | .edge a => d = b ∧ a = false

theorem adds_flip : Adds (!d) (!b) a ↔ Adds d b a := by
  cases a <;> simp [Adds]

theorem Move.tops (h : Move n d F G a L R) (e : Valid d n L R) :
    Has b (F ++ G) x ↔ Has b (L ++ R) x ∨ x = n+1 ∧ Adds d b a := by
  have z := perm_small e.1
  cases h with
  | cut d P Q G l r =>
    simp only [flatten_append, pack_flatten, small_append] at z
    have eq := top_split (b := b) (x := x) z.1.1.2 z.1.2
    simp only [has_append, has_cons, pack_has, eq, cutTag, Adds]
    cases d <;> cases b <;> simp <;> grind
  | first F G r =>
    simp only [flatten_append, pack_flatten, small_append] at z
    have eq := top_split (b := b) (x := x) (l := []) small_empty z.2.1
    simp only [nil_append, top_nil, false_or] at eq
    simp only [has_append,has_cons,pack_has,eq,Adds]
    cases b <;> simp <;> grind
  | last F G r =>
    simp only [flatten_append, pack_flatten, small_append] at z
    have eq := top_split (b := b) (x := x) (r := []) z.2.2 small_empty
    simp only [top_nil, false_or] at eq
    simp only [has_append,has_cons,pack_has,eq,Adds,has_nil]
    cases b <;> simp <;> grind

end P8.ZZ
