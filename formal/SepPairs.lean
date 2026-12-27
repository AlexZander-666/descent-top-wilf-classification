import SepBridge

/-! A triangular table suffices, including the diagonal by equality.
No classwise equidistribution result is used. -/
namespace P8.Sep

def perms : Nat → Word → List Word
  | 0, _ => [[]]
  | k+1, l => l.flatMap fun x => (perms k (l.erase x)).map (x :: ·)

theorem perms_complete {w l : Word} {k : Nat} (hp : w.Perm l) (h : l.length = k) :
    w ∈ perms k l := by
  induction k generalizing w l with
  | zero =>
    have he := List.length_eq_zero_iff.mp h
    subst l
    simp [perms,hp.eq_nil]
  | succ k ih =>
    cases w with
    | nil => simp [hp.symm.eq_nil] at h
    | cons x w =>
      have hx := hp.mem_iff.mp List.mem_cons_self
      have he : (l.erase x).length = k := by rw [List.length_erase_of_mem hx,h]; rfl
      rw [perms]
      exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr
        ⟨w,ih ((List.perm_cons x).mp (hp.trans (List.perm_cons_erase hx))) he,rfl⟩⟩

def link (p q : Word) : Prop :=
  Together p q ∨ ∃ (n : Nat) (S : Labels) (i j : Nat),
    4 ≤ n ∧ n ≤ 8 ∧ InBox n S ∧ i ≠ j ∧ Exact n p S i ∧ Exact n q S j

theorem link_symm {p q : Word} : link p q → link q p := by
  rintro ((rfl | ⟨g,hg,hp,hq⟩) | ⟨n,S,i,j,a,b,c,d,e,f⟩)
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨g,hg,hq,hp⟩)
  · exact .inr ⟨n,S,j,i,a,b,c,Ne.symm d,f,e⟩

theorem witness {n i j : Nat} {p q : Word} {S : Labels} (hs : InBox n S)
    (hp : Exact n p S i) (hq : Exact n q S j) (h : 4 ≤ n ∧ n ≤ 8 ∧ i ≠ j) :
    link p q := .inr ⟨n,S,i,j,h.1,h.2.1,hs,h.2.2,hp,hq⟩

def row (p : Word) (l : List Word) : Prop := ∀ q ∈ l, link p q

theorem stop {p : Word} : row p [] := by simp [row]

theorem nextCell {p q : Word} {l : List Word} (h : link p q) (t : row p l) :
    row p (q :: l) := List.forall_mem_cons.mpr ⟨h,t⟩

theorem nextRow {p : Word} {l : List Word} (h : row p l) (t : l.Pairwise link) :
    (p :: l).Pairwise link := List.pairwise_cons.mpr ⟨h,t⟩

theorem complete {p q : Word} {l : List Word} (hl : l.Pairwise link) (hp : p ∈ l)
    (hq : q ∈ l) : link p q := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hp with rfl|hp₁ <;> rcases List.mem_cons.mp hq with rfl|hq₁
    · exact .inl (.inl rfl)
    · exact head _ hq₁
    · exact link_symm (head _ hp₁)
    · exact ih tail hp₁ hq₁
end P8.Sep
