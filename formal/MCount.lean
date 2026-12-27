import MRight

namespace P8.M
open List
noncomputable section

theorem locate {α : Type} {w a b c d : List α} {x : α} (nd : w.Nodup)
    (e : w = a ++ x :: b) (f : w = c ++ x :: d) : a = c ∧ b = d := by
  have aux : ∀ (l r : List α), (x :: l).Nodup → (∃ u, x :: l = u ++ x :: r) → l = r := by
    rintro l r h ⟨u,hu⟩
    cases u with
    | nil => simpa using hu
    | cons y ys =>
      have k := (cons.inj hu).2
      exact False.elim ((nodup_cons.mp h).1 (by rw [k]; simp))
  have eq : b = d := by
    rcases append_eq_append_iff.mp (e.symm.trans f) with ⟨u,_,h⟩|⟨u,_,h⟩
    · exact aux b d (nodup_append.mp (e ▸ nd : (a ++ x :: b).Nodup)).2.1 ⟨u,h⟩
    · exact (aux d b (nodup_append.mp (f ▸ nd : (c ++ x :: d).Nodup)).2.1 ⟨u,h⟩).symm
  exact ⟨append_cancel_right (by rw [eq] at e; exact e.symm.trans f),eq⟩

theorem cuts_map {α : Type} (k : α → Bool) (z : Bits → Bool → Bits → Int)
    (w : List α) (f : α → Int)
    (eq : ∀ l p r, w = l ++ p::r → z (l.map k) (k p) (r.map k) = f p) :
    cuts (w.map k) z = (w.map f).sum := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    rw [map_cons,map_cons,cuts,sum_cons]
    rw [show z [] (k a) (w.map k) = f a from eq [] a w rfl]
    congr 1
    exact ih _ (fun l p r h => eq (a::l) p r (by simp [h]))

variable {a b w : Word} {s : Bool} {q : Rule} {N n : Nat}

def plug (N : Nat) (p : Place) : Word := p.1 ++ N::p.2
def permitted (op : Act) (p : Place) : Bool := allow op p.2.isEmpty
def kids (s : Bool) (q : Rule) (N : Nat) (w : Word) :=
  ((slots s q [] w).filter (permitted (q N))).map (plug N)
def value (s : Bool) (q : Rule) (v : V) (w : Word) := v (flag s q w) (pack (raw s q w))

theorem raw_insert (h : Small N (a ++ b)) (nd : (a ++ b).Nodup) (ok : Honest q (a ++ b))
    (g : arm s q a) {l r : List Place} (e : slots s q [] (a++b) = l ++ (a,b)::r) :
    r = later s q a b ∧
    (raw s q (a ++ N::b)).dropLast =
       newFront s (opened (q N)) (l.map (mark s)) (tag s a b) (r.map (mark s)) := by
  obtain ⟨p,p',old,new,em⟩ := split_at g b (N::b)
  obtain ⟨rfl,rfl⟩ := locate slot_nd old e
  refine ⟨rfl,?_⟩
  unfold raw
  rw [new,map_append,map_cons,← em]
  change (_ ++ tag s a (N::b) :: tailTags s q a (N::b)).dropLast = _
  rw [tag_max (h.sub (sublist_append_left _ _)),inserted_suffix h nd ok g,front_insert]
  rfl

theorem cut_value (h : Small N w) (nd : w.Nodup) (ok : Honest q w)
    (v : V) (l : List Place) (p : Place) (r : List Place)
    (e : slots s q [] w = l ++ p::r) :
    cost s (q N) v (flag s q w) (l.map (mark s)) (mark s p) (r.map (mark s)) =
      if permitted (q N) p then value s q v (plug N p) else 0 := by
  rcases p with ⟨a,b⟩
  have mem : (a,b) ∈ slots s q [] w := by rw [e]; simp
  obtain ⟨g,rfl⟩ := initial_mem.mp mem
  obtain ⟨rfl,t⟩ := raw_insert h nd ok g e
  unfold cost
  change (if allow (q N) (flag s q (a++b) && (tailTags s q a b).isEmpty)
           then _ else _) = _
  rw [end_test g]
  unfold value pack plug
  simp only
  rw [t,flag_insert h nd ok g]
  rfl

theorem sum_choose {α β : Type} (w : List α) (p : α → Bool) (z : α → β) (f : β → Int) :
    (((w.filter p).map z).map f).sum =
      (w.map (fun x => if p x then f (z x) else 0)).sum := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases e : p x <;> simp only [filter_cons,e,if_true,Bool.false_eq_true,if_false,map_cons,
      sum_cons,ih,Int.zero_add]

theorem one_step (s : Bool) (v : V) (hw : IsPerm n w) (ok : Honest q w) :
    ((kids s q (n+1) w).map (value s q v)).sum = value s q (step s (q (n+1)) v) w := by
  unfold kids
  rw [sum_choose]
  rw [← cuts_map (mark s) (cost s (q (n+1)) v (flag s q w)) _ _
         (cut_value (perm_small hw) (perm_nd hw) ok v)]
  exact cost_all s (q (n+1)) v _ _ raw_head

end
end P8.M
