import ZZMove

namespace P8.ZZ
open List

variable {d : Bool} {n m : Nat} {F G L R F' G' L' R' : Blocks} {a a' : Action}

theorem head_unique {α : Type} {p q s t : List α} {x y : α} (C : α → Prop)
    (e : p ++ x :: s = q ++ y :: t) (hx : C x) (hy : C y)
    (hp : ∀ a ∈ p, ¬ C a) (hq : ∀ a ∈ q, ¬ C a) :
    p = q ∧ x = y ∧ s = t := by
  have eq : p = q := by
    rcases append_eq_append_iff.mp e with ⟨u,h,k⟩|⟨u,h,k⟩
    · cases u with
      | nil => simpa using h.symm
      | cons z u =>
        have e : x = z := (cons.inj k).1
        exact (hq x (by simp [h,e]) hx).elim
    · cases u with
      | nil => simpa using h
      | cons z u =>
        have e : y = z := (cons.inj k).1
        exact (hp y (by simp [h,e]) hy).elim
  exact ⟨eq,cons.inj (append_inj_right e (congrArg length eq))⟩

theorem cut_bounds {P Q G : Blocks} {l r : Word}
    (e : Valid d (n+1) (P ++ (l ++ (n+1) :: r) :: Q) G) :
    Small (n+1) P.flatten ∧ Small (n+1) l ∧ Small (n+1) G.flatten := by
  have h := perm_small (valid_free.mp e).1
  simp only [flatten_append, pack_flatten, small_append] at h
  exact ⟨h.1.1.1,h.1.1.2,h.2.2⟩

theorem small_excl (h : Small m F.flatten) : ∀ v ∈ F, m ∉ v := by
  intro v e s
  exact Nat.lt_irrefl _ (h m (mem_flatten.mpr ⟨v,e,s⟩))

theorem cut_unique {P Q P' Q' : Blocks} {l r l' r' : Word}
    (e : P ++ (l ++ m :: r) :: Q = P' ++ (l' ++ m :: r') :: Q')
    (hp : Small m P.flatten) (hl : Small m l)
    (hp' : Small m P'.flatten) (hl' : Small m l') :
    P = P' ∧ Q = Q' ∧ l = l' ∧ r = r' := by
  obtain ⟨u,v,w⟩ := head_unique (fun t ↦ m ∈ t) e (by simp) (by simp)
    (small_excl hp) (small_excl hp')
  obtain ⟨g,_,k⟩ := head_unique (fun x ↦ x = m) v rfl rfl
    (fun x h ↦ Nat.ne_of_lt (hl x h)) (fun x h ↦ Nat.ne_of_lt (hl' x h))
  exact ⟨u,w,g,k⟩

theorem move_det (h : Move n d F G a L R) (h' : Move n d F' G' a' L' R')
    (e : Valid d (n+1) F G) (f : F = F') (g : G = G') :
    a = a' ∧ L = L' ∧ R = R' := by
  have e' : Valid d (n+1) F' G' := f ▸ g ▸ e
  cases h with
  | cut d P Q G l r =>
    obtain ⟨hp,hl,hg⟩ := cut_bounds e
    cases h' with
    | cut _ P' Q' G' l' r' =>
      obtain ⟨hp',hl',_⟩ := cut_bounds e'
      obtain ⟨rfl,rfl,rfl,rfl⟩ := cut_unique f hp hl hp' hl'
      simp [g]
    | first =>
      exact (Nat.lt_irrefl _ (hg (n+1) (by simp [g]))).elim
    | last =>
      exact (Nat.lt_irrefl _ (hg (n+1) (by simp [g]))).elim
  | first =>
    cases h' with
    | cut =>
      have hg := (cut_bounds e').2.2
      exact (Nat.lt_irrefl _ (hg (n+1) (by simp [← g]))).elim
    | first =>
      simp at g
      obtain ⟨rfl,rfl⟩ := g
      simp [f]
  | last F G r =>
    cases h' with
    | cut =>
      have hg := (cut_bounds e').2.2
      exact (Nat.lt_irrefl _ (hg (n+1) (by simp [← g]))).elim
    | last F' G' r' =>
      have g₀ := congrArg length g
      simp at g₀
      obtain ⟨rfl,p⟩ := append_inj g g₀
      simp at p
      simp [p,f]

theorem pack_len {l : Word} : (pack l).length = if l.isEmpty then 0 else 1 := by
  cases l <;> rfl

theorem pack_inj {l r : Word} (e : pack l = pack r) : l = r := by
  simpa using congrArg flatten e

theorem move_inj (h : Move n d F G a L R) (h' : Move n d F' G' a' L' R')
    (e : a = a') (f : L = L') (g : R = R') : F = F' ∧ G = G' := by
  cases h with
  | cut d P Q G l r =>
    cases h' with
    | cut _ P' Q' G' l' r' =>
      have eq : P.length = P'.length ∧ Q.length = Q'.length ∧
          l.isEmpty = l'.isEmpty ∧ r.isEmpty = r'.isEmpty := by
        cases d <;> simp [cutTag] at e <;> grind
      obtain ⟨hp,hq,hl,hr⟩ := eq
      obtain ⟨rfl,rfl⟩ := append_inj g hq
      rw [append_assoc,append_assoc] at f
      obtain ⟨rfl,p⟩ := append_inj f hp
      obtain ⟨pl,pr⟩ := append_inj p (by rw [pack_len,pack_len,hl])
      rw [pack_inj pl,pack_inj pr]
      exact ⟨rfl,rfl⟩
    | first => cases e
    | last => cases e
  | first =>
    cases h' with
    | cut => cases e
    | first =>
      simp at e
      obtain ⟨pl,rfl⟩ := append_inj g (by rw [pack_len,pack_len,e])
      rw [pack_inj pl]
      exact ⟨f,rfl⟩
  | last =>
    cases h' with
    | cut => cases e
    | last =>
      simp at e
      have gl := congrArg length g
      simp only [length_append,pack_len,e,Nat.add_right_cancel_iff] at gl
      obtain ⟨rfl,pl⟩ := append_inj g gl
      rw [pack_inj pl]
      exact ⟨f,rfl⟩

end P8.ZZ
