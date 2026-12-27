import MSeal

namespace P8.M
open List
open Classical
noncomputable section

abbrev Place := Word × Word

def arm (s : Bool) (q : Rule) (a : Word) : Prop := Good s a ∧ avail q a = true
def flag (s : Bool) (q : Rule) (a : Word) : Bool := decide (arm s q a)

def tag (s : Bool) (a : Word) : Word → Bool
  | [] => a.isEmpty
  | y::_ =>
    if s then
      match a.getLast? with
      | none => true
      | some x => decide (x < y)
    else a.all (fun x => x < y)

def mark (s : Bool) (g : Place) := tag s g.1 g.2

def here (s : Bool) (q : Rule) (a b : Word) : List Place :=
  if arm s q a then [(a,b)] else []

def later (s : Bool) (q : Rule) (a : Word) : Word → List Place
  | [] => []
  | x::b => here s q (a ++ [x]) b ++ later s q (a ++ [x]) b

def slots (s : Bool) (q : Rule) (a b : Word) := here s q a b ++ later s q a b
def tailTags (s : Bool) (q : Rule) (a b : Word) := (later s q a b).map (mark s)
def raw (s : Bool) (q : Rule) (w : Word) := (slots s q [] w).map (mark s)

variable {a a' b u v w : Word} {s : Bool} {q : Rule} {N x y : Nat}

theorem flag_iff : flag s q a = true ↔ arm s q a := by simp [flag]

theorem arm_empty : arm s q [] := by simp [arm,Good,avail]

theorem tag_empty : tag s [] b = true := by cases b <;> simp [tag]

theorem tag_max (h : Small N a) : tag s a (N::b) = true := by
  cases s
  · simpa [tag,Small] using h
  · cases e : a.getLast? with
    | none => simp [tag,e]
    | some x => simp [tag,e,h x (mem_of_getLast? e)]

theorem tag_right (ha : N ∈ a) (h : Small N b) : tag false a b = false := by
  cases b with
  | nil => exact isEmpty_eq_false_iff.mpr (fun e => by simp [e] at ha)
  | cons y b =>
    have i := h y (by simp)
    simp [tag]
    exact ⟨N,ha,Nat.le_of_lt i⟩

theorem tag_after (h : Small N b) : tag s (a ++ [N]) b = false := by
  cases s
  · exact tag_right (by simp : N ∈ a ++ [N]) h
  · cases b with
    | nil => exact isEmpty_eq_false_iff.mpr (by simp)
    | cons y b =>
      have i := h y (by simp)
      simp [tag,Nat.le_of_lt i]

theorem tag_true_snoc : tag true (a ++ [x]) (y::b) = decide (x < y) := by simp [tag]

theorem tag_terminal : tag s (a ++ [x]) [] = false := by
  exact isEmpty_eq_false_iff.mpr (by simp)

theorem here_mem : (u,v) ∈ here s q a b ↔ arm s q a ∧ a = u ∧ b = v := by
  unfold here
  split <;> simp_all [eq_comm]

theorem later_cons : later s q a (x::b) = slots s q (a++[x]) b := rfl

theorem slot_mem : (u,v) ∈ slots s q a b ↔
    arm s q u ∧ ∃ t : Word, b = t ++ v ∧ u = a ++ t := by
  induction b generalizing a with
  | nil =>
    simp [slots,later,here_mem,eq_comm]
    grind
  | cons x b ih =>
    rw [slots,later_cons,mem_append,here_mem,ih]
    constructor
    · rintro (⟨ha,rfl,rfl⟩|⟨hu,t,rfl,rfl⟩)
      · exact ⟨ha,[],rfl,by simp⟩
      · exact ⟨hu,x::t,rfl,by simp⟩
    · rintro ⟨hu,t,e,rfl⟩
      cases t with
      | nil =>
        simp only [nil_append] at e
        simp only [append_nil] at hu
        exact .inl ⟨hu,(append_nil _).symm,e⟩
      | cons y t =>
        rw [cons_append] at e
        obtain ⟨rfl,rfl⟩ := cons.inj e
        exact .inr ⟨hu,t,rfl,by simp⟩

theorem initial_mem : (u,v) ∈ slots s q [] w ↔ arm s q u ∧ w = u ++ v := by
  simp [slot_mem]

theorem slot_nd : (slots s q a b).Nodup := by
  induction b generalizing a with
  | nil => simp [slots,later,here]; split <;> simp
  | cons x b ih =>
    rw [slots,later_cons,nodup_append]
    refine ⟨by unfold here; split <;> simp,ih,?_⟩
    rintro ⟨p,r⟩ hm _ hn rfl
    obtain ⟨_,rfl,rfl⟩ := here_mem.mp hm
    obtain ⟨_,t,_,e⟩ := slot_mem.mp hn
    have := congrArg List.length e
    simp at this

theorem raw_head : (raw s q w).head? = some true := by
  simp [raw,slots,here,arm_empty,mark,tag_empty]

theorem dead_tail (g : ¬ Good s a) : tailTags s q a b = [] := by
  apply List.map_eq_nil_iff.mpr
  cases b with
  | nil => rfl
  | cons x b =>
    rw [later_cons]
    apply eq_nil_iff_forall_not_mem.mpr
    rintro ⟨u,v⟩ hm
    obtain ⟨⟨h,_⟩,t,_,rfl⟩ := slot_mem.mp hm
    exact g ((h.sub (sublist_append_left _ _)).sub (sublist_append_left _ _))

theorem tail_nil : tailTags s q a [] = [] := rfl

theorem tail_cons :
    tailTags s q a (x::b) =
      (if Good s (a ++ [x]) ∧ opened (q x) = true then [tag s (a ++ [x]) b] else []) ++
      tailTags s q (a ++ [x]) b := by
  simp only [tailTags,later,map_append,here,arm,avail_end]
  split <;> rfl

theorem split_slots (s : Bool) (q : Rule) (a u v v' : Word) :
    ∃ l l', slots s q a (u++v) = l ++ slots s q (a++u) v ∧
      slots s q a (u++v') = l' ++ slots s q (a++u) v' ∧
      l.map (mark s) = l'.map (mark s) := by
  induction u generalizing a with
  | nil => exact ⟨[],[],by simp⟩
  | cons x u ih =>
    obtain ⟨l,l',h,h',m⟩ := ih (a := a ++ [x])
    refine ⟨here s q a (x::(u++v)) ++ l,here s q a (x::(u++v')) ++ l',?_,?_,?_⟩
    · rw [cons_append,slots,later_cons,h]
      simp
    · rw [cons_append,slots,later_cons,h']
      simp
    · rw [map_append,map_append,m]
      unfold here
      split <;> rfl

theorem split_at (armU : arm s q u) (v v' : Word) :
    ∃ l l', slots s q [] (u++v) = l ++ (u,v) :: later s q u v ∧
      slots s q [] (u++v') = l' ++ (u,v') :: later s q u v' ∧
      l.map (mark s) = l'.map (mark s) := by
  obtain ⟨l,l',h,h',m⟩ := split_slots s q [] u v v'
  have eq : ∀ b, slots s q u b = (u,b)::later s q u b := by
    intro b
    simp [slots,here,armU]
  simp only [nil_append,eq] at h h'
  exact ⟨l,l',h,h',m⟩

theorem tail_end (h : arm s q (a ++ b)) (hb : b ≠ []) :
    ∃ w, tailTags s q a b = w ++ [false] := by
  induction b generalizing a with
  | nil => contradiction
  | cons x b ih =>
    rw [tail_cons]
    cases b with
    | nil =>
      obtain ⟨g,o⟩ := h
      rw [avail_end] at o
      exact ⟨[],by simp [tail_nil,g,o,tag_terminal]⟩
    | cons y b =>
      obtain ⟨r,e⟩ := ih (a:=a++[x]) (by simpa using h) (by simp)
      rw [e,← append_assoc]
      exact ⟨_,rfl⟩

theorem end_test (h : arm s q a) :
    (flag s q (a++b) && (tailTags s q a b).isEmpty) = b.isEmpty := by
  by_cases hb : b = []
  · subst b
    simp [tail_nil,flag,h]
  · rw [isEmpty_eq_false_iff.mpr hb]
    by_cases ha : arm s q (a ++ b)
    · obtain ⟨w,e⟩ := tail_end ha hb
      simp [e,snoc_not_empty]
    · simp [flag,ha]

theorem tail_dead (h : ¬ Good s (a ++ [x])) : tailTags s q a (x::b) = [] := by
  rw [tail_cons,dead_tail h]
  simp [h]

end
end P8.M
