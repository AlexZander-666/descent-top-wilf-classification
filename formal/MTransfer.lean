import MSums

namespace P8.M

inductive Act where
  | free | down | last

def allow : Act → Bool → Bool
  | .free, _ => true
  | .down, f => !f
  | .last, f => f

def opened : Act → Bool
  | .free => true
  | _ => false

abbrev V := Bool → Option Bits → Int
def front : Bits → Option Bits
  | [] => none
  | _ :: w => some w.reverse

def pack (raw : Bits) := front raw.dropLast
def pos (v : V) (f : Bool) : F := fun w => v f (some w)
def jv (v : V) : V := fun f s => match s with
  | none => v f none
  | some w => J (pos v f) w

def base (op : Act) (v : V) (f : Bool) : Int :=
  if allow op f then
    if opened op then v f (some []) else v false none
  else 0

def act (side : Bool) (op : Act) (a z : F) (f : Bool) : F :=
  match op with
  | .free => if side then add (add (R (Y a)) (X a)) (K (Y z))
             else add (add (P (Y a)) (X a)) (L (X z))
  | .down => if side then add (R a) (add (K z) (if f then (fun _ => 0) else a))
             else add (P a) (add (L z) (if f then (fun _ => 0) else a))
  | .last => if f then z else fun _ => 0

def step (side : Bool) (op : Act) (v : V) : V := fun f s => match s with
  | none => base op v f
  | some w => act side op (pos v f) (pos v false) f w

theorem act_J (op : Act) (a z : F) (f : Bool) :
    act false op (J a) (J z) f = J (act true op a z f) := by
  cases op with
  | free =>
    change add (add (P (Y (J a))) (X (J a))) (L (X (J z))) =
      J (add (add (R (Y a)) (X a)) (K (Y z)))
    rw [J_add,show X (J z) = J (Y z) by funext; rfl,L_J]
    congr 1
    funext w
    exact congrFun (P_J a) (true::w)
  | down =>
    cases f <;> simp only [act,Bool.false_eq_true,if_false,if_true,P_J,L_J,J_add,J_const]
  | last =>
    cases f <;> simp [act,J_const]

theorem step_jv (op : Act) (v : V) : step false op (jv v) = jv (step true op v) := by
  funext f s
  cases s with
  | none =>
    cases op <;> cases f <;> rfl
  | some w => exact congrFun (act_J op (pos v f) (pos v false) f) w

theorem jv_const (i : Int) : jv (fun _ _ => i) = (fun _ _ => i) := by
  funext f s
  cases s with
  | none => rfl
  | some w => exact congrFun (J_const i) w

def bump (b : Bool) (l : Bits) : Bits := if b then l ++ [true] else l

def newFront (side b : Bool) (l : Bits) (c : Bool) (r : Bits) : Bits :=
  if r.isEmpty || (!side && !c) then bump b l
  else pad l ((if side then pref r.dropLast else r.dropLast.length) + b.toNat)

def newFlag (side b f : Bool) (c : Bool) (r : Bits) : Bool :=
  if r.isEmpty then f && b
  else if side then f && !(r.dropLast.contains true) else f && c

def cost (side : Bool) (op : Act) (v : V) (f : Bool) (l : Bits) (c : Bool) (r : Bits) : Int :=
  if allow op (f && r.isEmpty)
  then v (newFlag side (opened op) f c r) (front (newFront side (opened op) l c r))
  else 0

theorem v_front (v : V) (f : Bool) (w : Bits) (h : w ≠ []) :
    v f (front w) = atBits (pos v f) w := by
  cases w
  · contradiction
  · rfl

theorem cuts_zero {α : Type} (a : List α) : cuts a (fun _ _ _ => 0) = 0 := by
  induction a with
  | nil => rfl
  | cons h a ih => simp [cuts,ih]

def arrow (b : Bool) (a : F) := if b then Y a else a
def sharp (b : Bool) (a : F) := if b then X a else a

theorem v_pad (v : V) (f b : Bool) (l : Bits) (n : Nat) :
    v f (front (pad l (n + b.toNat))) = atBits (arrow b (pos v f)) (pad l n) := by
  rw [v_front v f _ (pad_ne _ _)]
  cases b
  · rfl
  · rw [Bool.toNat_true,pad_succ,atBits_snoc _ _ (pad_ne _ _)]
    rfl

theorem v_bump (v : V) (f b : Bool) (l : Bits) (h : l ≠ []) :
    v f (front (bump b l)) = atBits (sharp b (pos v f)) l := by
  cases b
  · exact v_front v f _ h
  · change v f (front (l ++ [true])) = _
    rw [v_front v f (l ++ [true]) (by simp),atBits_snoc _ _ h]
    rfl

theorem snoc_not_empty (r : Bits) (e : Bool) : (r ++ [e]).isEmpty = false := by
  cases r <;> rfl

theorem cost_a (op : Act) (v : V) (f : Bool) (l : Bits) (c : Bool) (r : Bits) (e : Bool)
    (h : c = false → l ≠ []) (ha : allow op false = true) :
    cost false op v f l c (r ++ [e]) =
       aEntry (arrow (opened op) (pos v f)) (sharp (opened op) (pos v false)) l c r := by
  cases c
  · simp [cost, newFlag,newFront,snoc_not_empty,ha,aEntry,v_bump _ _ _ _ (h rfl)]
  · simp [cost, newFlag,newFront,snoc_not_empty,ha,aEntry,v_pad]

theorem cost_b (op : Act) (v : V) (f : Bool) (l : Bits) (c : Bool) (r : Bits) (e : Bool)
    (ha : allow op false = true) :
    cost true op v f l c (r ++ [e]) =
       bEntry (arrow (opened op) (pos v f)) (arrow (opened op) (pos v false)) l c r := by
  by_cases h : true ∈ r
  · simp [cost,newFlag,newFront,snoc_not_empty,ha,bEntry,h,v_pad]
  · simp [cost,newFlag,newFront,snoc_not_empty,ha,bEntry,h,v_pad,pref_none r h]

theorem cost_end (side : Bool) (op : Act) (v : V) (f : Bool) (w : Bits) (e : Bool) :
    cost side op v f (true::w) e [] =
       (match op with
       | .free => X (pos v f) w.reverse
       | .down => if f then 0 else pos v f w.reverse
       | .last => if f then pos v false w.reverse else 0) := by
  cases op <;> cases f <;> simp [cost,newFlag,newFront,allow,opened,bump,front,pos,X]

theorem cost_skip (side : Bool) (v : V) (f : Bool) (w : Bits) (e : Bool) :
    cuts w (fun l c r => cost side .last v f l c (r ++ [e])) = 0 := by
  simp only [cost,allow,snoc_not_empty,Bool.and_false,Bool.false_eq_true,if_false,cuts_zero]

theorem cost_all (side : Bool) (op : Act) (v : V) (f : Bool) (raw : Bits)
    (head : raw.head? = some true) :
    cuts raw (cost side op v f) = step side op v f (pack raw) := by
  induction raw using snoc_ind with
  | nil => contradiction
  | snoc l d _ =>
    rw [cuts_snoc]
    cases l with
    | nil =>
      cases op <;> cases f <;> simp [cuts,cost,step,base,allow,opened,newFlag,newFront,pack,bump,front]
    | cons h w =>
      have : h = true := by simpa using head
      subst h
      rw [cost_end,show pack ((true::w) ++ [d]) = some w.reverse by simp only [pack,List.dropLast_concat,front]]
      by_cases openLeft : allow op false = true
      · cases side
        · have m := cuts_congr (true::w) (fun l c r => cost false op v f l c (r ++ [d]))
              _ (fun l c r e => cost_a op v f l c r d (by
                intro hc hl
                subst l c
                simp at e) openLeft)
          rw [m,cuts_a]
          cases op <;> cases f <;>
            simp [step,act,arrow,sharp,opened,add,allow] at * <;> omega
        · simp only [cost_b op v f _ _ _ d openLeft]
          rw [cuts_b]
          cases op <;> cases f <;>
            simp [step,act,arrow,opened,add,allow] at * <;> omega
      · have h : op = .last := by cases op <;> simp [allow] at *
        subst op
        rw [cost_skip]
        cases f <;> simp [step,act]

end P8.M
