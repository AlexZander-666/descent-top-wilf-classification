import ZZCore

namespace P8.ZZ
open List

def Top (b : Bool) (w : Word) (x : Nat) := T (if b then w.reverse else w) x
def Has (b : Bool) (F : Blocks) (x : Nat) := ∃ w ∈ F, Top b w x

def pack : Word → Blocks
  | [] => []
  | y :: w => [y :: w]

variable {d b : Bool} {x y m : Nat} {w t u v l r : Word} {F G : Blocks}

@[simp] theorem pack_full : Full (pack w) := by cases w <;> simp [pack]
@[simp] theorem pack_flatten : (pack w).flatten = w := by cases w <;> simp [pack]
@[simp] theorem pack_free : Free d (pack w) t ↔ Good d w t := by
  cases w <;> simp [pack, Free, Good]

@[simp] theorem has_nil : ¬ Has b [] x := by simp [Has]
@[simp] theorem has_cons : Has b (w :: F) x ↔ Top b w x ∨ Has b F x := by
  simp [Has, or_and_right, exists_or]

@[simp] theorem has_append : Has b (F ++ G) x ↔ Has b F x ∨ Has b G x := by
  simp [Has, or_and_right, exists_or]

@[simp] theorem t_nil : ¬ T [] x := by
  rintro ⟨u,y,v,h,_⟩
  simp at h

@[simp] theorem top_nil : ¬ Top b [] x := by simp [Top]

@[simp] theorem pack_has : Has b (pack w) x ↔ Top b w x := by cases w <;> simp [pack]

theorem t_cons :
    T (y :: w) x ↔ T w x ∨ (x = y ∧ ∃ z v, w = z :: v ∧ z < y) := by
  constructor
  · rintro ⟨u,z,v,h,e⟩
    cases u with
    | nil =>
      simp at h
      exact Or.inr ⟨h.1.symm, z,v,h.2,by omega⟩
    | cons a l =>
      simp at h
      exact Or.inl ⟨l,z,v,h.2,e⟩
  · rintro (⟨u,z,v,h,e⟩|⟨rfl,z,v,h,e⟩)
    · exact ⟨y :: u,z,v,by simp [h],e⟩
    · exact ⟨[],z,v,by simp [h],e⟩

theorem t_split (hl : Small m l) (hr : Small m r) :
    T (l ++ m :: r) x ↔ T l x ∨ T r x ∨ x = m ∧ r ≠ [] := by
  induction l with
  | nil =>
    cases r with
    | nil => simp [t_cons]
    | cons y r =>
      have h := (small_cons.mp hr).1
      simp [t_cons, h]
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := small_cons.mp hl
    rw [cons_append, t_cons, ih hl, t_cons (w := l)]
    cases l with
    | nil => simp [Nat.not_lt_of_ge (Nat.le_of_lt hy)]
    | cons z l =>
      simp only [cons_append, cons.injEq]
      grind

theorem top_split (hl : Small m l) (hr : Small m r) :
    Top b (l ++ m :: r) x ↔
      Top b l x ∨ Top b r x ∨ x = m ∧ (if b then l else r) ≠ [] := by
  cases b with
  | false => exact t_split hl hr
  | true =>
    have f : Small m r.reverse := by simpa [Small] using hr
    have g : Small m l.reverse := by simpa [Small] using hl
    simp only [Top, if_true, reverse_append, reverse_cons, append_assoc, singleton_append]
    rw [t_split f g]
    simp only [ne_eq, reverse_eq_nil_iff]
    grind

end P8.ZZ
