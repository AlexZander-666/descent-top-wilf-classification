import MPattern
import MTransfer
import Complement

namespace P8.M
open List

abbrev Rule := Nat → Act

def fits : Act → Nat → Word → Prop
  | .free, _, _ => True
  | .down, x, y::_ => y < x
  | .down, _, [] => False
  | .last, _, v => v = []

def Honest (q : Rule) (w : Word) : Prop :=
  ∀ (u : Word) (x : Nat) (v : Word), w = u ++ x::v → fits (q x) x v

def avail (q : Rule) (a : Word) : Bool :=
  match a.getLast? with
  | none => true
  | some x => opened (q x)

variable {a b w : Word} {x y N n : Nat} {q : Rule}

theorem honest_nil : Honest q [] := by
  intro u x v e
  simp at e

theorem honest_cons : Honest q (x :: w) ↔ fits (q x) x w ∧ Honest q w := by
  constructor
  · intro h
    exact ⟨h [] _ _ rfl,fun u z v e => h (x::u) z v (by simp [e])⟩
  · rintro ⟨h,g⟩ u z v e
    cases u with
    | nil =>
      simp only [nil_append,cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact h
    | cons y u => exact g _ _ _ (cons.inj e).2

theorem rise_open (h : Honest q (a ++ x::y::b)) (lt : x < y) : opened (q x) = true := by
  have hx := h a x _ rfl
  cases e : q x <;> simp [e,fits,opened] at * <;> omega

theorem avail_end : avail q (a ++ [x]) = opened (q x) := by simp [avail]

theorem avail_tail (h : b ≠ []) : avail q (a ++ b) = avail q b := by
  simp [avail,getLast?_append,getLast?_eq_some_getLast h]

theorem fits_max (h : Small N b) (op : Act) :
    fits op N b ↔ allow op b.isEmpty = true := by
  cases b with
  | nil => cases op <;> simp [fits,allow]
  | cons x b =>
    have i := h x (by simp)
    cases op <;> simp [fits,allow,i]

theorem fits_cut (i : x < N) (op : Act) :
    fits op x (N::b) ↔ fits op x b ∧ opened op = true := by
  cases op <;> simp [fits,opened,Nat.le_of_lt i]

theorem honest_insert (h : Small N (a ++ b)) :
    Honest q (a ++ N::b) ↔ Honest q (a ++ b) ∧ avail q a = true ∧ allow (q N) b.isEmpty = true := by
  induction a with
  | nil =>
    simp only [nil_append] at *
    rw [honest_cons, fits_max h]
    simp [avail,and_comm]
  | cons x a ih =>
    have i := h x (by simp)
    have s : Small N (a ++ b) := h.sub ((Sublist.refl _).cons _)
    rw [cons_append,cons_append,honest_cons,honest_cons,ih s]
    cases a with
    | nil =>
      simp [fits_cut i,avail]
      grind
    | cons y a =>
      have e : fits (q x) x ((y::a) ++ N :: b) ↔ fits (q x) x ((y::a) ++ b) := by
        cases q x <;> simp [fits]
      have f := avail_tail (q:=q) (a:=[x]) (b:=y::a) (by simp)
      change avail q (x::y::a) = _ at f
      rw [e,f]
      simp only [and_assoc]

theorem perm_insert :
    IsPerm (n+1) (a ++ (n+1)::b) ↔ IsPerm n (a ++ b) := by
  have e : range' 1 (n+1) = range' 1 n ++ [n+1] := by
    rw [← range'_append (s:=1) (m:=n) (n:=1)]
    simp [Nat.add_comm]
  unfold IsPerm
  rw [e]
  have t : (n+1)::range' 1 n ~ range' 1 n ++ [n+1] :=
    perm_append_comm (l₁:=[n+1]) (l₂:=range' 1 n)
  constructor
  · intro p
    exact (perm_middle.symm.trans (p.trans t.symm)).cons_inv
  · intro p
    exact perm_middle.trans ((p.cons _).trans t)

theorem perm_small (hw : IsPerm n w) : Small (n+1) w :=
  fun _ hx => Nat.lt_succ_of_le ((mem_box hw).mp hx).2

theorem perm_nd (hw : IsPerm n w) : w.Nodup :=
  hw.nodup_iff.mpr (nodup_range' 1)

end P8.M
