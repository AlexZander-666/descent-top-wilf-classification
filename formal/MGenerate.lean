import MCount

namespace P8.M
open List
noncomputable section

def Valid (s : Bool) (q : Rule) (n : Nat) (w : Word) :=
  IsPerm n w ∧ Avoid w (pat s) ∧ Honest q w

def gen (s : Bool) (q : Rule) : Nat → List Word
  | 0 => [[]]
  | n+1 => (gen s q n).flatMap (kids s q (n+1))

variable {a b u v w z : Word} {n N : Nat} {q : Rule} {s : Bool}

theorem valid_insert : Valid s q (n+1) (a ++ (n+1)::b) ↔
    Valid s q n (a++b) ∧ arm s q a ∧ allow (q (n+1)) b.isEmpty = true := by
  by_cases hw : IsPerm n (a++b)
  · unfold Valid arm
    rw [perm_insert,legal (perm_small hw),honest_insert (perm_small hw)]
    grind
  · simp [Valid,perm_insert,hw]

theorem kid_mem : z ∈ kids s q N w ↔
    ∃ a b : Word, w = a++b ∧ z = a ++ N::b ∧ arm s q a ∧ allow (q N) b.isEmpty = true := by
  unfold kids
  rw [mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    obtain ⟨i,j⟩ := mem_filter.mp h
    exact ⟨a,b,(initial_mem.mp i).2,rfl,(initial_mem.mp i).1,j⟩
  · rintro ⟨a,b,e,rfl,h,k⟩
    exact ⟨(a,b),mem_filter.mpr ⟨initial_mem.mpr ⟨h,e⟩,k⟩,rfl⟩

theorem gen_mem : w ∈ gen s q n ↔ Valid s q n w := by
  induction n generalizing w with
  | zero =>
    simp only [gen,mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Perm.refl _,four.mpr (by simp),honest_nil⟩
    · exact fun h => Perm.eq_nil h.1
  | succ n ih =>
    rw [gen,mem_flatMap]
    constructor
    · rintro ⟨z,m,k⟩
      obtain ⟨a,b,rfl,rfl,h,i⟩ := kid_mem.mp k
      exact valid_insert.mpr ⟨ih.mp m,h,i⟩
    · intro h
      obtain ⟨a,b,rfl⟩ := mem_iff_append.mp ((mem_box h.1).mpr
          (show 1 ≤ n+1 ∧ n+1 ≤ n+1 by omega))
      obtain ⟨ok,g,i⟩ := valid_insert.mp h
      exact ⟨a++b,ih.mpr ok,kid_mem.mpr ⟨a,b,rfl,rfl,g,i⟩⟩

theorem kid_nd (hw : IsPerm n w) : (kids s q (n+1) w).Nodup := by
  unfold kids Nodup
  apply pairwise_map.mpr
  refine Pairwise.imp_of_mem ?_ (Pairwise.filter _ slot_nd)
  rintro ⟨a,b⟩ ⟨u,v⟩ hi _ ne e
  obtain ⟨_,rfl⟩ := initial_mem.mp (mem_filter.mp hi).1
  have nd := perm_nd (perm_insert.mpr hw)
  obtain ⟨rfl,rfl⟩ := locate nd (a:=a) (b:=b) (c:=u) (d:=v) rfl e
  exact ne rfl

theorem parent_unique (hw : IsPerm n w) (h : z ∈ kids s q (n+1) w)
    (k : z ∈ kids s q (n+1) u) : w = u := by
  obtain ⟨a,b,rfl,rfl,_,_⟩ := kid_mem.mp h
  obtain ⟨p,r,rfl,e,_,_⟩ := kid_mem.mp k
  obtain ⟨rfl,rfl⟩ := locate (perm_nd (perm_insert.mpr hw)) rfl e
  rfl

theorem flatten_nd (l : List Word) (nd : l.Nodup) (h : ∀ w ∈ l, IsPerm n w) :
    (l.flatMap (kids s q (n+1))).Nodup := by
  induction l with
  | nil => exact nodup_nil
  | cons w l ih =>
    obtain ⟨m,d⟩ := nodup_cons.mp nd
    have hw := h w (by simp)
    rw [flatMap_cons,nodup_append]
    refine ⟨kid_nd hw,ih d (fun v hv => h v (mem_cons_of_mem _ hv)),?_⟩
    rintro z hz _ i rfl
    obtain ⟨v,hv,k⟩ := mem_flatMap.mp i
    exact m ((parent_unique hw hz k).symm ▸ hv)

theorem gen_nd (s : Bool) (q : Rule) (n : Nat) : (gen s q n).Nodup := by
  induction n with
  | zero => simp [gen]
  | succ n ih => exact flatten_nd _ ih (fun _ m => (gen_mem.mp m).1)

def total (s : Bool) (q : Rule) (n : Nat) (v : V) :=
  ((gen s q n).map (value s q v)).sum

theorem eval_flat {α β : Type} (l : List α) (z : α → List β) (f : β → Int) :
    ((l.flatMap z).map f).sum = (l.map (fun a => ((z a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [flatMap_cons,map_append,sum_append,ih,map_cons,sum_cons]

theorem total_step (s : Bool) (q : Rule) (n : Nat) (v : V) :
    total s q (n+1) v = total s q n (step s (q (n+1)) v) := by
  unfold total
  rw [gen,eval_flat]
  congr 1
  exact map_congr_left fun _ h => one_step s v (gen_mem.mp h).1 (gen_mem.mp h).2.2

theorem total_zero (s : Bool) (q : Rule) (v : V) : total s q 0 v = v true none := by
  have rr : raw s q [] = [true] := by simp [raw,slots,later,here,arm_empty,mark,tag_empty]
  simp [total,gen,value,rr,flag,arm_empty,pack,front]

theorem transfer (q : Rule) (n : Nat) (v : V) : total false q n (jv v) = total true q n v := by
  induction n generalizing v with
  | zero => rw [total_zero,total_zero]; rfl
  | succ n ih => rw [total_step,total_step,step_jv,ih]

theorem total_one (s : Bool) (q : Rule) (n : Nat) :
    total s q n (fun _ _ => 1) = Int.ofNat (gen s q n).length := by
  unfold total
  generalize gen s q n = w
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [map_cons,sum_cons,ih,length_cons]
    change (1:Int) + (w.length:Int) = ((w.length+1:Nat):Int)
    omega

theorem gen_length (q : Rule) (n : Nat) :
    (gen false q n).length = (gen true q n).length := by
  have h := transfer q n (fun _ _ => 1)
  rw [jv_const,total_one,total_one] at h
  exact Int.ofNat_inj.mp h

end
end P8.M
