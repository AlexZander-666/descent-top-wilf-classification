import MAlgebra

namespace P8.M

/-- Sum over a marked entry and the exact prefix and suffix on its two sides. -/
def cuts {α : Type} (a : List α) (z : List α → α → List α → Int) : Int :=
  match a with
  | [] => 0
  | x :: r => z [] x r + cuts r (fun l y t => z (x::l) y t)

theorem cuts_congr {α : Type} (a : List α) (z z' : List α → α → List α → Int)
    (e : ∀ l x r, a = l ++ x :: r → z l x r = z' l x r) :
    cuts a z = cuts a z' := by
  induction a generalizing z z' with
  | nil => rfl
  | cons h a ih =>
    rw [cuts, cuts, e [] h a rfl]
    congr 1
    exact ih _ _ (fun l x r hl => e (h::l) x r (by simp [hl]))

theorem cuts_snoc {α : Type} (a : List α) (x : α) (z : List α → α → List α → Int) :
    cuts (a ++ [x]) z = cuts a (fun l y r => z l y (r ++ [x])) + z a x [] := by
  induction a generalizing z with
  | nil => simp [cuts]
  | cons h a ih =>
    rw [List.cons_append, cuts, ih, cuts, Int.add_assoc]

theorem snoc_ind {α : Type} {motive : List α → Prop}
    (nil : motive []) (snoc : ∀ l c, motive l → motive (l ++ [c])) (l : List α) : motive l := by
  suffices ∀ u : List α, motive u.reverse by simpa using this l.reverse
  intro u
  induction u with
  | nil => exact nil
  | cons h u ih => rw [List.reverse_cons]; exact snoc _ _ ih

def atBits (a : F) (s : Bits) := a s.tail.reverse

def pad (l : Bits) (n : Nat) := (l ++ [true]) ++ List.replicate n false

def aEntry (a z : F) (l : Bits) (c : Bool) (r : Bits) : Int :=
  if c then atBits a (pad l r.length) else atBits z l

def pref : Bits → Nat
  | [] => 0
  | true :: _ => 0
  | false :: r => pref r + 1

theorem pref_append (r : Bits) (c : Bool) : pref (r ++ [c]) =
    if true ∈ r ∨ c = true then pref r else r.length + 1 := by
  induction r with
  | nil => cases c <;> rfl
  | cons h r ih =>
    cases h
    · simp [pref,ih]; split <;> simp
    · simp [pref]

theorem pref_none (r : Bits) (h : true ∉ r) : pref r = r.length := by
  induction r with
  | nil => rfl
  | cons b r ih =>
    cases b
    · simp [pref,ih (by simp_all)]
    · simp at h

def bEntry (a z : F) (l : Bits) (_c : Bool) (r : Bits) : Int :=
  if true ∈ r then atBits z (pad l (pref r)) else atBits a (pad l r.length)

theorem atBits_snoc (a : F) (l : Bits) (h : l ≠ []) (c : Bool) :
    atBits a (l ++ [c]) = atBits (fun w => a (c :: w)) l := by
  cases l with
  | nil => contradiction
  | cons d l => simp [atBits]

theorem pad_succ (l : Bits) (n : Nat) : pad l (n+1) = pad l n ++ [false] := by
  simp only [pad,List.replicate_succ',List.append_assoc]

theorem pad_ne (l : Bits) (n : Nat) : pad l n ≠ [] := by simp [pad]

theorem a_snoc (a z : F) (l : Bits) (c d : Bool) (r : Bits) :
    aEntry a z l c (r ++ [d]) = aEntry (Y a) z l c r := by
  cases c
  · rfl
  · simp only [aEntry, if_true, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add,pad_succ]
    exact atBits_snoc a _ (pad_ne _ _) false

theorem b_snoc (a z : F) (l : Bits) (c d : Bool) (r : Bits) :
    bEntry a z l c (r ++ [d]) = bEntry (if d then z else Y a) z l c r := by
  by_cases h : true ∈ r
  · simp [bEntry,h,pref_append]
  · cases d
    · simp only [bEntry,List.mem_append,List.mem_singleton,h,or_false,
        Bool.true_eq_false,if_false,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,pad_succ]
      exact atBits_snoc a _ (pad_ne _ _) false
    · simp [bEntry,h,pref_append,pref_none r h]

theorem cuts_a (a z : F) (w : Bits) :
    cuts (true::w) (aEntry a z) = P a w.reverse + L z w.reverse := by
  induction w using snoc_ind generalizing a with
  | nil => simp [cuts,aEntry,pad,atBits,P,L]
  | snoc w c ih =>
    rw [← List.cons_append, cuts_snoc]
    simp only [a_snoc]
    rw [ih, List.reverse_append]
    cases c
    · simp [P, L, aEntry, atBits, Int.add_assoc]
    · simp [P, L, aEntry, atBits, X, pad]; omega

theorem cuts_b (a z : F) (w : Bits) :
    cuts (true::w) (bEntry a z) = R a w.reverse + K z w.reverse := by
  induction w using snoc_ind generalizing a with
  | nil => simp [cuts,bEntry,pad,atBits,R,K]
  | snoc w c ih =>
    rw [← List.cons_append, cuts_snoc]
    simp only [b_snoc]
    rw [ih, List.reverse_append]
    cases c <;> simp [R, K, bEntry, atBits, X, pad] <;> omega

end P8.M
