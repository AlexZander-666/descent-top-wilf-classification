import ZZStat

namespace P8.ZZ
open List

variable {d : Bool} {n x : Nat} {u v w l r : Word} {P Q F G : Blocks}

theorem perm_del :
    IsPerm (n+1) (u ++ (n+1) :: v) ↔ IsPerm n (u ++ v) := by
  have h : (range' 1 (n+1)).Perm ((n+1) :: range' 1 n) := by
    rw [range'_concat, Nat.one_mul, Nat.add_comm 1 n]
    exact perm_append_comm
  constructor
  · intro e
    exact (perm_middle.symm.trans (e.trans h)).cons_inv
  · intro e
    exact perm_middle.trans ((e.cons _).trans h.symm)

theorem perm_small (h : IsPerm n w) : Small (n+1) w := by
  intro x e
  exact Nat.lt_succ_of_le ((mem_box h).mp e).2

theorem valid_free_aux (hs : Small (n+1) (P.flatten ++ l ++ r ++ Q.flatten ++ G.flatten)) :
    Free d (P ++ (l ++ (n+1) :: r) :: Q) G.flatten ∧ Mono d G.flatten ↔
    Free d (P ++ pack l ++ pack r) (Q ++ G).flatten ∧ Mono d (Q ++ G).flatten := by
  simp only [small_append] at hs
  obtain ⟨⟨⟨⟨hp,hl⟩,hr⟩,hq⟩,hg⟩ := hs
  have ht := small_append.mpr ⟨hq,hg⟩
  simp only [free_append, Free, flatten_append, flatten_cons, append_assoc, cons_append,
    pack_flatten, pack_free, free_del hp, good_split hl hr ht]
  constructor
  · rintro ⟨⟨a,⟨b,c,e⟩,_⟩,_⟩
    exact ⟨⟨a,b,c⟩,e⟩
  · rintro ⟨⟨a,b,c⟩,e⟩
    exact ⟨⟨a,⟨b,c,e⟩,mono_free e⟩,e.sub (sublist_append_right _ _)⟩

theorem valid_free :
    Valid d (n+1) (P ++ (l ++ (n+1) :: r) :: Q) G ↔
    Valid d n (P ++ pack l ++ pack r) (Q ++ G) := by
  have pe :
      IsPerm (n+1) ((P ++ (l ++ (n+1) :: r) :: Q).flatten ++ G.flatten) ↔
      IsPerm n (P.flatten ++ l ++ r ++ Q.flatten ++ G.flatten) := by
    simpa only [flatten_append,flatten_cons,append_assoc,cons_append] using
      (perm_del (n := n) (u := P.flatten ++ l) (v := r ++ Q.flatten ++ G.flatten))
  have p' : (P ++ pack l ++ pack r).flatten ++ (Q ++ G).flatten =
      P.flatten ++ l ++ r ++ Q.flatten ++ G.flatten := by simp
  unfold Valid
  rw [pe,p']
  apply and_congr_right
  intro e
  rw [valid_free_aux (perm_small e)]
  simp [and_assoc]

theorem mono_first {m : Nat} (h : Small m w) :
    Mono false (m :: w) ↔ Mono false w := by
  refine ⟨fun f ↦ f.sub ((Sublist.refl _).cons _), ?_⟩
  intro f a b e s
  rcases sublist_cons_iff.mp s with p | ⟨t,eq,p⟩
  · exact f _ _ e p
  · cases eq
    have := h b (singleton_sublist.mp p)
    exact Nat.lt_asymm e this

theorem mono_last {m : Nat} (h : Small m w) :
    Mono true (w ++ [m]) ↔ Mono true w := by
  have rev : ∀ z : Word, Mono true z ↔ Mono false z.reverse := by
    intro z
    constructor
    · intro f a b e s
      exact f b a e (by simpa using s.reverse)
    · intro f a b e s
      exact f b a e (by simpa using s.reverse)
  rw [rev, rev w, reverse_append]
  exact mono_first (by simpa [Small] using h)

theorem valid_first :
    Valid false (n+1) F (((n+1) :: r) :: G) ↔
    Valid false n F (pack r ++ G) := by
  unfold Valid
  simp only [flatten_cons, cons_append, flatten_append, pack_flatten, full_cons, true_and, full_append, pack_full, perm_del]
  apply and_congr_right
  intro e
  obtain ⟨hf,ht⟩ := small_append.mp (perm_small e)
  have a := free_del (d := false) (u := []) (v := r ++ G.flatten) hf
  rw [mono_first ht]
  simp only [nil_append] at a
  rw [a]
  simp

theorem valid_last :
    Valid true (n+1) F (G ++ [r ++ [n+1]]) ↔
    Valid true n F (G ++ pack r) := by
  unfold Valid
  simp only [flatten_cons, flatten_nil, append_nil, flatten_append, pack_flatten, full_cons,
    full_append, full_empty, 
    and_true, pack_full]
  have p : IsPerm (n+1) (F.flatten ++ (G.flatten ++ (r ++ [n+1]))) ↔
      IsPerm n (F.flatten ++ (G.flatten ++ r)) := by
    simpa only [append_nil,append_assoc] using
      (perm_del (n := n) (u := F.flatten ++ G.flatten ++ r) (v := []))
  rw [p]
  apply and_congr_right
  intro e
  obtain ⟨hf,ht⟩ := small_append.mp (perm_small e)
  rw [← append_assoc G.flatten r, mono_last ht]
  have a := free_del (d := true) (u := G.flatten ++ r) (v := []) hf
  rw [append_nil] at a
  rw [a]
  simp
 
end P8.ZZ
