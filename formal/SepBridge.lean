import SepEnumerate

/-! A permutation generator with local descent-top constraints. -/
namespace P8.Sep

theorem nodup_gen (s : Word) {k : Nat} (g : Option Nat → Bool) {l : Word} (hl : l.Nodup) :
    (gen s k l g).Nodup := by
  induction k generalizing l g with
  | zero => simp only [gen]; split <;> simp
  | succ k ih =>
    rw [gen, List.Nodup, List.pairwise_flatMap]
    refine ⟨fun x _ => List.pairwise_map.mpr ?_, List.Pairwise.imp ?_ (List.Pairwise.filter _ hl)⟩
    · exact List.Pairwise.imp (fun _h e => _h (List.cons.inj e).2)
        (ih _ (hl.erase x))
    · intro x y ne u hu v hv e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
      exact ne (List.cons.inj e).1

theorem T_mem {w : Word} {x : Nat} (h : T w x) : x ∈ w := by
  obtain ⟨u,y,v,rfl,_⟩ := h
  simp

theorem T_cons {x y : Nat} {w : Word} :
    T (x :: w) y ↔ (x = y ∧ down x w.head? = true) ∨ T w y := by
  constructor
  · rintro ⟨_ | ⟨z,u⟩,a,v,e,h⟩
    · obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact .inl ⟨rfl,decide_eq_true h⟩
    · exact .inr ⟨u,a,v,(List.cons.inj e).2,h⟩
  · rintro (⟨rfl,h⟩ | ⟨u,a,v,e,h⟩)
    · cases w with
      | nil => contradiction
      | cons z w => exact ⟨[],z,w,rfl,of_decide_eq_true h⟩
    · exact ⟨x :: u,a,v,congrArg (x :: ·) e,h⟩

def valid (s w : Word) : Prop := ∀ y ∈ w, T w y ↔ y ∈ s

theorem valid_cons {s w : Word} {x : Nat} (h : x ∉ w) :
    valid s (x :: w) ↔ allow s x w.head? = true ∧ valid s w := by
  have hx : ¬ T w x := fun e => h (T_mem e)
  have ha : allow s x w.head? = true ↔ (down x w.head? = true ↔ x ∈ s) := by
    rw [allow, beq_iff_eq, ← List.contains_iff_mem]
    exact Bool.eq_iff_iff
  simp only [valid, List.forall_mem_cons, T_cons, hx, ha, true_and, or_false]
  apply and_congr_right'
  exact forall_congr' fun y => forall_congr' fun hy =>
    by simp [show x ≠ y from fun e => h (e ▸ hy)]

theorem mem_gen {s w l : Word} {k : Nat} {g : Option Nat → Bool}
    (hl : l.Nodup) (hk : l.length = k) :
    w ∈ gen s k l g ↔ w.Perm l ∧ g w.head? = true ∧ valid s w := by
  induction k generalizing l w g with
  | zero =>
    have e := List.length_eq_zero_iff.mp hk
    subst l
    cases w <;> simp [gen, valid]
  | succ k ih =>
    rw [gen, List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,hw⟩
      obtain ⟨hlx,hg⟩ := List.mem_filter.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      have he : (l.erase x).length = k := by rw [List.length_erase_of_mem hlx,hk]; rfl
      obtain ⟨hp,ha,hs⟩ := (ih (hl.erase x) he).mp hv
      have p := (hp.cons x).trans (List.perm_cons_erase hlx).symm
      exact ⟨p,hg,(valid_cons (List.nodup_cons.mp (p.symm.nodup hl)).1).mpr ⟨ha,hs⟩⟩
    · rintro ⟨hp,hg,hs⟩
      cases w with
      | nil => simp [hp.symm.eq_nil] at hk
      | cons x v =>
        have hlx := hp.mem_iff.mp List.mem_cons_self
        have he : (l.erase x).length = k := by rw [List.length_erase_of_mem hlx,hk]; rfl
        have h := (valid_cons (List.nodup_cons.mp (hp.symm.nodup hl)).1).mp hs
        exact ⟨x,List.mem_filter.mpr ⟨hlx,hg⟩,
          List.mem_map.mpr ⟨v,(ih (hl.erase x) he).mpr
            ⟨(List.perm_cons x).mp (hp.trans (List.perm_cons_erase hlx)),h⟩,rfl⟩⟩

theorem tail_iff {P : Word → Prop} {f : Nat → Word → Bool} {w : Word}
    (hn : ¬ P [])
    (step : ∀ x t, f x t = true ↔ ∃ v, v.Sublist t ∧ P (x :: v)) :
    someTail f w = true ↔ ∃ v, v.Sublist w ∧ P v := by
  induction w with
  | nil => simp [someTail, hn]
  | cons x t ih =>
    simp [someTail, step, ih, List.sublist_cons_iff, or_and_right, exists_or, or_comm]
    grind

theorem last_tail (f : Nat → Bool) (w : Word) :
    someTail (fun x _ => f x) w = true ↔
    ∃ v, v.Sublist w ∧ ∃ x, v = [x] ∧ f x = true := by
  apply tail_iff (by simp)
  simp
  grind

theorem hit_iff (r : Test) (w : Word) :
    hit r w = true ↔ ∃ v, v.Sublist w ∧ ∃ a b c d, v = [a,b,c,d] ∧ pass r a b c d := by
  apply tail_iff (by simp)
  intro a t
  apply tail_iff (by simp)
  intro b u
  rw [Bool.and_eq_true]
  have h : someTail (fun c v => r.three a b c &&
      someTail (fun d _ => r.four a b c d) v) u = true ↔
      ∃ v, v.Sublist u ∧ ∃ c d, v = [c,d] ∧ r.three a b c ∧ r.four a b c d := by
    apply tail_iff (by simp)
    intro c v
    rw [Bool.and_eq_true, last_tail (r.four a b c)]
    simp only [List.cons.injEq]
    grind
  rw [h]
  simp only [List.cons.injEq, pass, Bool.and_eq_true]
  grind

def correct (p : Word) (r : Test) : Prop :=
  p.length = 4 ∧ ∀ a b c d, pass r a b c d ↔ SameOrder [a,b,c,d] p

theorem avoid_iff {p : Word} {r : Test} (hr : correct p r) (w : Word) :
    (!hit r w) = true ↔ Avoid w p := by
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hit_iff]
  apply not_congr
  constructor
  · rintro ⟨v,hv,a,b,c,d,rfl,h⟩
    exact ⟨_,hv,(hr.2 a b c d).mp h⟩
  · rintro ⟨v,hv,h⟩
    have hl := h.1.trans hr.1
    match v with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at hl
    | [a,b,c,d] => exact ⟨_,hv,a,b,c,d,rfl,(hr.2 a b c d).mpr h⟩

theorem equip_list {P : Word → Prop} {l : List Word}
    (hn : l.Nodup) (hm : ∀ w, w ∈ l ↔ P w) :
    Equip {w : Word // P w} (Fin l.length) :=
  ⟨fun w => ⟨l.idxOf w.val,List.idxOf_lt_length_of_mem ((hm _).mpr w.property)⟩,
    fun i => ⟨l[i.val],(hm _).mp (List.getElem_mem i.isLt)⟩,
    fun _ => Subtype.ext (List.getElem_idxOf _),
    fun i => Fin.ext (hn.idxOf_getElem i.val i.isLt)⟩

def labels (s : Word) : Labels := fun x => x ∈ s

theorem exact_tally {n k : Nat} {p s : Word} {r : Test} (hr : correct p r)
    (hs : InBox n (labels s)) (hc : tally n s r = k) :
    Exact n p (labels s) k := by
  subst k
  apply equip_list (List.Pairwise.filter _ (nodup_gen s _ (List.nodup_range' 1)))
  intro w
  rw [List.mem_filter, mem_gen (List.nodup_range' 1) (List.length_range' ..), avoid_iff hr]
  constructor
  · rintro ⟨⟨hp,_,h⟩,ha⟩
    refine ⟨hp,ha,fun x => ⟨fun ht => (h x (T_mem ht)).mp ht,fun hx => ?_⟩⟩
    obtain ⟨b,e⟩ := hs x hx
    have hm : x ∈ w := hp.mem_iff.mpr (List.mem_range'.mpr ⟨x-1,by omega,by simp; omega⟩)
    exact (h x hm).mpr hx
  · rintro ⟨hp,ha,h⟩
    exact ⟨⟨hp,rfl,fun x _ => h x⟩,ha⟩

theorem tally_sum (k : Nat) (s : Word) (r : Test) :
    tally (k+1) s r = ((List.range' 1 (k+1)).map (branch k s r)).sum := by
  simp [tally,gen,List.filter_flatMap,List.length_flatMap,List.filter_map,
    Function.comp_def]
  rw [List.filter_eq_self.mpr (by simp)]
  rfl

theorem swap4 (P : Nat → Nat → Prop) :
    (∀ i j, i < 4 → j < 4 → P i j) ↔ (∀ i, i < 4 → ∀ j, j < 4 → P i j) :=
  ⟨fun h i hi j => h i j hi,fun h i j hi => h i hi j⟩

end P8.Sep
