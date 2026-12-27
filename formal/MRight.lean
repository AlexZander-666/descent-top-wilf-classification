import MSites

namespace P8.M
open List
noncomputable section

variable {a a' b t w : Word} {x y N : Nat} {s c : Bool} {q : Rule}

/-- Extension is compared only within a previously good prefix.
    A witness already outside it remains a witness after insertion. -/
def Guard (s : Bool) (a a' b : Word) (c : Bool) : Prop :=
  ∀ (t r : Word), b = t ++ r → t ≠ [] →
    (Good s (a' ++ t) ↔ Good s (a ++ t) ∧ if s then Fall t else c = true)

theorem guard_max (h : Small N (a ++ b)) (nd : (a ++ b).Nodup) :
    Guard s a (a ++ [N]) b (tag s a b) := by
  intro t r e ht
  subst b
  have sub : a ++ t <+ a ++ (t ++ r) := (sublist_append_left t r).append_left a
  rw [append_assoc,singleton_append,good_max (h.sub sub)]
  apply and_congr_right
  intro g
  cases s
  · cases t with
    | nil => contradiction
    | cons y t =>
      rw [if_neg (by decide : ¬false = true),bound_local g (nd.sublist sub)]
      simp [tag]
  · rfl

theorem fall_one : Fall [x] := by
  intro u v _ h
  have := h.length_le
  simp at this

theorem fall_cons : Fall (x::y::t) ↔ ¬ x < y ∧ Fall (y::t) := by
  constructor
  · intro h
    exact ⟨fun i => h _ _ i ((nil_sublist _).cons_cons _ |>.cons_cons _),
           fun u v i p => h _ _ i (p.cons x)⟩
  · rintro ⟨xy,h⟩ u v i p
    rcases sublist_cons_iff.mp p with old|⟨l,e,pl⟩
    · exact h _ _ i old
    cases e
    rcases mem_cons.mp (singleton_sublist.mp pl) with rfl|hv
    · omega
    · exact h y v (by omega) ((singleton_sublist.mpr hv).cons_cons _)

theorem Guard.headA (g : Guard false a a' (x::b) c) :
    Good false (a'++[x]) ↔ Good false (a++[x]) ∧ c = true :=
  g [x] b rfl (by simp)

theorem Guard.headB (g : Guard true a a' (x::b) c) :
    Good true (a'++[x]) ↔ Good true (a++[x]) := by
  simpa [fall_one] using g [x] b rfl (by simp)

theorem Guard.nextA (g : Guard false a a' (x::b) c) :
    Guard false (a++[x]) (a'++[x]) b c := by
  intro t r e _
  simpa using g (x::t) r (by simp [e]) (by simp)

theorem Guard.nextB (g : Guard true a a' (x::y::b) c) (d : ¬ x < y) :
    Guard true (a++[x]) (a'++[x]) (y::b) c := by
  intro t r e ht
  cases t with
  | nil => contradiction
  | cons u t =>
    obtain ⟨rfl,rfl⟩ := cons.inj e
    simpa [fall_cons,d] using g (x::y::t) r (by simp) (by simp)

theorem Guard.stopB (g : Guard true a a' (x::y::b) c) (d : x < y) :
    ¬ Good true ((a'++[x])++[y]) := by
  simpa [fall_cons,d] using g [x,y] b rfl (by simp)

theorem afterA (g : Guard false a a' b c) (hn : N ∈ a') (sm : Small N b) :
    tailTags false q a' b =
      (if c then replicate (tailTags false q a b).length false else []) := by
  induction b generalizing a a' with
  | nil => simp [tail_nil]
  | cons x b ih =>
    have h : Small N b := sm.sub ((Sublist.refl b).cons _)
    have e := ih (a:=a++[x]) (a':=a'++[x]) g.nextA (mem_append_left _ hn) h
    rw [tail_cons,tail_cons,e,g.headA,tag_right (mem_append_left [x] hn) h]
    cases c
    · simp
    · by_cases good : Good false (a ++ [x]) ∧ opened (q x) = true
      · simp [good.1,good.2,replicate_succ]
      · simp [good]

def clip : Bits → Bits
  | [] => []
  | true :: _ => [true]
  | false :: r => false :: clip r

theorem afterB (g : Guard true a a' b c) (ok : Honest q (a ++ b)) :
    tailTags true q a' b = clip (tailTags true q a b) := by
  induction b generalizing a a' with
  | nil => rfl
  | cons x b ih =>
    by_cases act : Good true (a ++ [x])
    · have act' := g.headB.mpr act
      rw [tail_cons,tail_cons]
      cases b with
      | nil =>
        by_cases h : opened (q x) = true <;> simp [act,act',h,tail_nil,tag_terminal,clip]
      | cons y b =>
        rw [tag_true_snoc,tag_true_snoc]
        by_cases d : x < y
        · rw [tail_dead (g.stopB d)]
          simp [act,act',rise_open ok d,d,clip]
        · have eq := ih (a:=a++[x]) (a':=a'++[x]) (g.nextB d) (by simpa using ok)
          rw [eq]
          by_cases h : opened (q x) = true <;> simp [act,act',h,d,clip]
    · have act' : ¬ Good true (a'++[x]) := fun e => act (g.headB.mp e)
      rw [tail_dead act',tail_dead act,clip]

theorem visible_fall (ok : Honest q (a ++ b)) (g : Good true (a ++ b)) :
    Fall b ↔ true ∉ tailTags true q a b := by
  induction b generalizing a with
  | nil => simp [Fall,tail_nil]
  | cons x b ih =>
    have act : Good true (a ++ [x]) :=
      g.sub ((nil_sublist b |>.cons_cons x).append_left a)
    rw [tail_cons]
    cases b with
    | nil => simp [fall_one,tag_terminal,tail_nil]
    | cons y b =>
      rw [tag_true_snoc,fall_cons]
      by_cases h : x < y
      · simp [h,act,rise_open ok h]
      · rw [ih (a:=a++[x]) (by simpa using ok) (by simpa using g)]
        by_cases o : opened (q x) = true <;> simp [o,h,act]

def retain (s c : Bool) (r : Bits) : Bits :=
  if s then clip r else if c then replicate r.length false else []

theorem retained (h : Small N (a ++ b)) (nd : (a ++ b).Nodup) (ok : Honest q (a ++ b)) :
    tailTags s q (a ++ [N]) b = retain s (tag s a b) (tailTags s q a b) := by
  cases s
  · exact afterA (guard_max h nd) (by simp : N ∈ a ++ [N]) (h.sub (sublist_append_right _ _))
  · exact afterB (guard_max h nd) ok

theorem flag_insert (h : Small N (a ++ b)) (nd : (a ++ b).Nodup)
    (ok : Honest q (a ++ b)) (g : arm s q a) :
    flag s q (a ++ N::b) =
      newFlag s (opened (q N)) (flag s q (a++b)) (tag s a b) (tailTags s q a b) := by
  by_cases hb : b = []
  · subst b
    rw [append_nil] at h
    simp [flag,arm,tail_nil,newFlag,good_end h,g.1,g.2,avail_end]
  · have ha : avail q (a ++ N::b) = avail q (a ++ b) := by
      rw [← singleton_append (x:=N),← append_assoc, avail_tail hb,avail_tail hb]
    have gd := guard_max (s:=s) h nd b [] (append_nil _).symm hb
    rw [append_assoc,singleton_append] at gd
    by_cases both : arm s q (a++b)
    · have old := flag_iff.mpr both
      obtain ⟨r,he⟩ := tail_end both hb
      rw [old,he]
      cases s
      · simp [newFlag,snoc_not_empty,flag,arm,gd,ha,both.1,both.2]
      · have fl := visible_fall ok both.1
        rw [he] at fl
        simp [newFlag,snoc_not_empty,flag,arm,gd,ha,both.1,both.2,fl]
    · have no : ¬arm s q (a ++ N::b) := by
        intro new
        exact both ⟨(gd.mp new.1).1,ha ▸ new.2⟩
      simp [flag,newFlag,both,no]

def push (b : Bool) (w : Bits) : Bits := if b then false::w else w

theorem inserted_suffix (h : Small N (a ++ b)) (nd : (a ++ b).Nodup)
    (ok : Honest q (a ++ b)) (g : arm s q a) :
    tailTags s q a (N::b) =
      push (opened (q N)) (retain s (tag s a b) (tailTags s q a b)) := by
  rw [tail_cons,good_end (h.sub (sublist_append_left _ _)),tag_after (h.sub (sublist_append_right _ _)),
    retained h nd ok]
  cases e : opened (q N) <;> simp [g.1,push]

theorem clip_front (r : Bits) (d : Bool) :
    (clip (r ++ [d])).dropLast = replicate (pref r) false := by
  induction r with
  | nil => cases d <;> rfl
  | cons c r ih =>
    cases c
    · rw [cons_append,clip,dropLast_cons_of_ne_nil,ih,pref,replicate_succ]
      cases r with
      | nil => cases d <;> simp [clip]
      | cons c r => cases c <;> simp [clip]
    · rfl

theorem pushed (l r : Bits) (b : Bool) (n : Nat) (hr : r ≠ [])
    (e : r.dropLast = replicate n false) :
    (l ++ true :: push b r).dropLast = pad l (n + b.toNat) := by
  cases b
  · rw [show l ++ true :: push false r = (l ++ [true]) ++ r by simp [push],
        dropLast_append_of_ne_nil hr,e]
    rfl
  · rw [show l ++ true :: push true r = (l ++ [true]) ++ false::r by simp [push],
        dropLast_append_of_ne_nil (by simp : false::r ≠ []),dropLast_cons_of_ne_nil hr,e]
    simp only [Bool.toNat_true,pad,replicate_succ]

theorem pushed_empty (l : Bits) (b : Bool) :
    (l ++ true :: push b []).dropLast = bump b l := by
  cases b
  · exact dropLast_concat
  · rw [show l ++ true::push true [] = (l ++ [true]) ++ [false] by simp [push],dropLast_concat]
    rfl

theorem front_insert (l r : Bits) (b : Bool) :
    (l ++ true :: push b (retain s c r)).dropLast = newFront s b l c r := by
  induction r using snoc_ind with
  | nil =>
    rw [show retain s c [] = [] by cases s <;> cases c <;> rfl,pushed_empty]
    simp [newFront]
  | snoc r d _ =>
    cases s
    · cases c
      · rw [show retain false false (r ++ [d]) = [] by rfl,pushed_empty]
        simp [newFront]
      · simp only [newFront,snoc_not_empty,retain,Bool.false_eq_true,if_false,if_true,
          Bool.not_true,Bool.and_false,Bool.or_false,dropLast_concat,length_append,
          length_cons,length_nil,Nat.zero_add]
        apply pushed
        · simp
        · rw [replicate_succ',dropLast_concat]
    · simp only [newFront,snoc_not_empty,retain,if_true,Bool.not_true,Bool.false_and,
        Bool.or_false,Bool.false_eq_true,if_false,dropLast_concat]
      apply pushed _ _ _ _ _ (clip_front r d)
      cases r with
      | nil => cases d <;> simp [clip]
      | cons c r => cases c <;> simp [clip]

end
end P8.M
