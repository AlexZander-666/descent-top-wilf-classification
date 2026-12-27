import Transport

/-! A block carries a suffix beyond a separator larger than every remaining letter.
    The direction false denotes 3412, true denotes 3421. -/

namespace P8.ZZ
open List

abbrev Blocks := List Word

def Bad (d : Bool) (a b : Nat) : Prop := if d then b < a else a < b

def Mono (d : Bool) (v : Word) : Prop :=
  ∀ a b, Bad d a b → ¬ [a,b] <+ v

def Low (d : Bool) (x : Nat) (v : Word) : Prop :=
  ∀ a b, a < x → b < x → Bad d a b → ¬ [a,b] <+ v

def Site (d : Bool) (x : Nat) : Word → Word → Prop
  | [], t => Low d x t
  | y :: z, t => if x < y then Low d x (z ++ t) else Site d x z t

def Good (d : Bool) : Word → Word → Prop
  | [], _ => True
  | x :: z, t => Site d x z t ∧ Good d z t

def Free (d : Bool) : Blocks → Word → Prop
  | [], _ => True
  | w :: z, t => Good d w (z.flatten ++ t) ∧ Free d z t

def Full (B : Blocks) : Prop := ∀ w ∈ B, w ≠ []

def Valid (d : Bool) (n : Nat) (F G : Blocks) : Prop :=
  IsPerm n (F.flatten ++ G.flatten) ∧ Full F ∧ Full G ∧ Free d F G.flatten ∧ Mono d G.flatten

def Small (m : Nat) (w : Word) : Prop := ∀ x ∈ w, x < m

variable {d : Bool} {x a b m : Nat} {w t u v r l : Word} {F G : Blocks}

@[simp] theorem small_empty : Small m [] := by simp [Small]
@[simp] theorem small_cons : Small m (x :: w) ↔ x < m ∧ Small m w := by simp [Small]
@[simp] theorem small_append : Small m (u ++ v) ↔ Small m u ∧ Small m v := by
  simp [Small, or_imp, forall_and]

@[simp] theorem full_empty : Full [] := by simp [Full]
@[simp] theorem full_cons : Full (w :: F) ↔ w ≠ [] ∧ Full F := by simp [Full]
@[simp] theorem full_append : Full (F ++ G) ↔ Full F ∧ Full G := by
  simp [Full, or_imp, forall_and]

theorem Mono.sub (h : Mono d v) (s : u <+ v) : Mono d u :=
  fun a b e p ↦ h a b e (p.trans s)

theorem Mono.low (h : Mono d v) : Low d x v :=
  fun a b _ _ ↦ h a b

theorem mono_site (h : Mono d (w ++ t)) : Site d x w t := by
  induction w with
  | nil => exact (show Mono d t from h).low
  | cons y w ih =>
    have f : Mono d (w ++ t) := h.sub ((Sublist.refl _).cons y)
    rw [Site]
    split
    · exact f.low
    · exact ih f

theorem mono_good (h : Mono d (w ++ t)) : Good d w t := by
  induction w with
  | nil => exact True.intro
  | cons y w ih =>
    have f : Mono d (w ++ t) := h.sub ((Sublist.refl _).cons y)
    exact ⟨mono_site f, ih f⟩

theorem mono_free (h : Mono d (F.flatten ++ t)) : Free d F t := by
  induction F with
  | nil => exact True.intro
  | cons w F ih =>
    rw [flatten_cons, append_assoc] at h
    exact ⟨mono_good h, ih (h.sub (sublist_append_right _ _))⟩

theorem remove_big {q : Word} (h : m ∉ q) :
    q <+ u ++ m :: v ↔ q <+ u ++ v := by
  constructor
  · intro s
    obtain ⟨q₁,q₂,rfl,s₁,s₂⟩ := sublist_append_iff.mp s
    rcases sublist_cons_iff.mp s₂ with s | ⟨z,rfl,_⟩
    · exact s₁.append s
    · exact (h (by simp)).elim
  · exact fun s ↦ s.trans (((Sublist.refl v).cons m).append_left u)

theorem low_del (h : x < m) :
    Low d x (u ++ m :: v) ↔ Low d x (u ++ v) := by
  unfold Low
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  by_cases ha : a < x
  · by_cases hb : b < x
    · rw [remove_big (q := [a,b]) (by simp; omega)]
    · simp [hb]
  · simp [ha]

theorem site_del (h : x < m) :
    Site d x w (u ++ m :: v) ↔ Site d x w (u ++ v) := by
  induction w with
  | nil => exact low_del h
  | cons y w ih =>
    rw [Site, Site]
    split
    · rw [← append_assoc, ← append_assoc w u v, low_del h]
    · exact ih

theorem good_del (h : Small m w) :
    Good d w (u ++ m :: v) ↔ Good d w (u ++ v) := by
  induction w with
  | nil => exact Iff.rfl
  | cons y w ih =>
    obtain ⟨a,b⟩ := small_cons.mp h
    rw [Good, Good, site_del a, ih b]

theorem free_del (h : Small m F.flatten) :
    Free d F (u ++ m :: v) ↔ Free d F (u ++ v) := by
  induction F with
  | nil => exact Iff.rfl
  | cons w F ih =>
    obtain ⟨a,b⟩ := small_append.mp (show Small m (w ++ F.flatten) from h)
    rw [Free, Free, ← append_assoc, ← append_assoc F.flatten u v, good_del a, ih b]

theorem site_split (h : x < m) :
    Site d x (l ++ m :: r) t ↔ Site d x l (r ++ t) := by
  induction l with
  | nil => simp [Site, h]
  | cons y l ih =>
    rw [cons_append, Site, Site]
    split
    · rw [append_assoc, cons_append, low_del h]
    · exact ih

theorem site_max (h : Small m r) :
    Site d m r t ↔ Low d m t := by
  induction r with
  | nil => exact Iff.rfl
  | cons y r ih =>
    obtain ⟨a,b⟩ := small_cons.mp h
    rw [Site, if_neg (by omega), ih b]

theorem low_max (h : Small m t) :
    Low d m t ↔ Mono d t := by
  refine ⟨fun f a b e p ↦ ?_, Mono.low⟩
  exact f a b (h _ (p.subset (by simp))) (h _ (p.subset (by simp))) e p

theorem good_split (hl : Small m l) (hr : Small m r) (ht : Small m t) :
    Good d (l ++ m :: r) t ↔ Good d l (r ++ t) ∧ Good d r t ∧ Mono d t := by
  induction l with
  | nil => simp [Good, site_max hr, low_max ht, and_comm]
  | cons y l ih =>
    obtain ⟨a,b⟩ := small_cons.mp hl
    simp only [cons_append, Good, site_split a, ih b, and_assoc]

theorem free_append :
    Free d (F ++ G) t ↔ Free d F (G.flatten ++ t) ∧ Free d G t := by
  induction F with
  | nil => simp [Free]
  | cons w F ih => simp only [cons_append, Free, flatten_append, append_assoc, ih, and_assoc]

end P8.ZZ
