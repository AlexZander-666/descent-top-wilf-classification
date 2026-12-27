import Transport
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Data.List.Basic

/-! Positions and blocks. The anchors are the prefix through k and all later
letters larger than k. A slot is identified by the number of anchors preceding it. -/
namespace P8.ZY

abbrev p (w : Word) (x : Nat) := w.idxOf x
variable {u v w : Word} {k x y z a b i j : Nat}

theorem strict {x y : Nat} (hx : x ∈ w) (ne : x ≠ y) : p w x ≠ p w y :=
  fun h ↦ ne ((List.idxOf_inj hx).mp h)

theorem byPos {R : Nat → Nat → Prop} (hw : w.Nodup) :
    w.Pairwise R ↔ ∀ x ∈ w, ∀ y ∈ w, p w x < p w y → R x y := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h x hx y hy hp
    have e := h _ _ (List.idxOf_lt_length_of_mem hx) (List.idxOf_lt_length_of_mem hy) hp
    simpa [List.getElem_idxOf] using e
  · intro h i j hi hj hij
    exact h _ (List.getElem_mem hi) _ (List.getElem_mem hj)
      (by rw [p, p, hw.idxOf_getElem, hw.idxOf_getElem]; exact hij)

theorem byOrder (hw : w.Nodup) (hv : v.Nodup) (e : w.Perm v)
    (h : ∀ x ∈ w, ∀ y ∈ w, p w x < p w y → p v x < p v y) : w = v := by
  apply List.Perm.eq_of_pairwise (le := fun x y ↦ p v x < p v y) _ ((byPos hw).mpr h)
    ((byPos hv).mpr (by intros; assumption)) e
  intros
  omega

def L (k : Nat) (w : Word) (x : Nat) : Prop := x ∈ w ∧ x < k ∧ p w k < p w x
def A (k : Nat) (w : Word) (x : Nat) : Prop := x ∈ w ∧ ¬ L k w x

theorem anchor (hx : x ∈ w) (h : k ≤ x) : A k w x := ⟨hx, fun t ↦ by have := t.2.1; omega⟩
theorem pre (hx : x ∈ w) (h : p w x ≤ p w k) : A k w x :=
  ⟨hx, fun t ↦ by have := t.2.2; omega⟩
theorem A.bound (ha : A k w a) (h : p w k < p w a) : k < a := by
  have : ¬ a < k := fun lt ↦ ha.2 ⟨ha.1, lt, h⟩
  have : k ≠ a := by rintro rfl; omega
  omega
theorem casesAL (hx : x ∈ w) (k : Nat) : A k w x ∨ L k w x :=
  (Classical.em (L k w x)).elim Or.inr (fun h ↦ Or.inl ⟨hx,h⟩)

open Classical in
noncomputable def front (k : Nat) (w : Word) (x : Nat) : Finset Nat :=
  w.toFinset.filter (fun a ↦ A k w a ∧ p w a < p w x)

noncomputable def s (k : Nat) (w : Word) (x : Nat) : Nat := (front k w x).card

theorem memFront : a ∈ front k w x ↔ A k w a ∧ p w a < p w x := by
  classical
  simp only [front, Finset.mem_filter, List.mem_toFinset]
  exact ⟨And.right, fun h ↦ ⟨h.1.1,h⟩⟩

theorem frontMono (h : p w x ≤ p w y) : front k w x ⊆ front k w y := by
  intro a ha
  obtain ⟨aa,lt⟩ := memFront.mp ha
  exact memFront.mpr ⟨aa,by omega⟩

theorem smono (k : Nat) (h : p w x ≤ p w y) : s k w x ≤ s k w y :=
  Finset.card_le_card (frontMono h)
theorem slt (h : s k w x < s k w y) : p w x < p w y :=
  lt_of_not_ge (fun g ↦ (not_lt_of_ge (smono k g)) h)

theorem beforeA (ha : A k w a) : p w a < p w x ↔ s k w a < s k w x := by
  refine ⟨fun h ↦ Finset.card_lt_card ⟨frontMono h.le, fun he ↦ ?_⟩, slt⟩
  exact (lt_irrefl _) (memFront.mp (he (memFront.mpr ⟨ha,h⟩))).2

theorem afterL (ha : A k w a) (hx : L k w x) :
    p w x < p w a ↔ s k w x ≤ s k w a := by
  have e := beforeA (x := x) ha
  have n := strict hx.1 (show x ≠ a by rintro rfl; exact ha.2 hx)
  omega

theorem gap (hx : L k w x) (h : s k w x < s k w y) :
    ∃ a, A k w a ∧ p w x < p w a ∧ p w a < p w y := by
  have n : ¬ front k w y ⊆ front k w x := fun e ↦ (not_lt_of_ge (Finset.card_le_card e)) h
  obtain ⟨a,ay,ax⟩ := Finset.not_subset.mp n
  obtain ⟨ha,lt⟩ := memFront.mp ay
  have ne := strict hx.1 (show x ≠ a by rintro rfl; exact ha.2 hx)
  have : ¬ p w a < p w x := fun hh ↦ ax (memFront.mpr ⟨ha,hh⟩)
  exact ⟨a,ha,by omega,lt⟩

theorem inside (_hx : L k w x) (hz : z ∈ w) (h : s k w x = s k w y)
    (l : p w x < p w z) (r : p w z < p w y) : L k w z ∧ s k w z = s k w x := by
  have m := smono k l.le
  have n := smono k r.le
  refine ⟨?_, by omega⟩
  rcases casesAL hz k with a|b
  · have := (beforeA a).mp r
    omega
  · exact b

/-- The common data of two words up to a permutation of the nonempty low blocks. -/
structure Match (k : Nat) (w v : Word) : Prop where
  perm : w.Perm v
  low : ∀ x, L k w x ↔ L k v x
  fixed : ∀ {a}, A k w a → s k w a = s k v a
  fwd : ∀ {x}, L k w x → ∃ y, L k v y ∧ s k v y = s k w x
  bwd : ∀ {x}, L k v x → ∃ y, L k w y ∧ s k w y = s k v x
  block : ∀ {x y}, L k w x → L k w y → (s k w x = s k w y ↔ s k v x = s k v y)
  inner : ∀ {x y}, L k w x → L k w y → s k w x = s k w y →
    (p w x < p w y ↔ p v x < p v y)

namespace Match
variable (m : Match k w v)
include m
theorem anc (a : Nat) : A k w a ↔ A k v a := by rw [A,A,m.perm.mem_iff, m.low]

theorem symm : Match k v w := by
  refine ⟨m.perm.symm, fun x ↦ (m.low x).symm, fun ha ↦ (m.fixed ((m.anc _).mpr ha)).symm,
    m.bwd,m.fwd,fun hx hy ↦ (m.block ((m.low _).mpr hx) ((m.low _).mpr hy)).symm,?_⟩
  intro x y hx hy h
  have a := (m.low _).mpr hx
  have b := (m.low _).mpr hy
  exact (m.inner a b ((m.block a b).mpr h)).symm

theorem trans (q : Match k v u) : Match k w u := by
  refine ⟨m.perm.trans q.perm, fun x ↦ (m.low x).trans (q.low x),
    fun ha ↦ (m.fixed ha).trans (q.fixed ((m.anc _).mp ha)), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := m.fwd hx
    obtain ⟨z,hz,f⟩ := q.fwd hy
    exact ⟨z,hz,f.trans e⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := q.bwd hx
    obtain ⟨z,hz,f⟩ := m.bwd hy
    exact ⟨z,hz,f.trans e⟩
  · intro x y hx hy
    exact (m.block hx hy).trans (q.block ((m.low _).mp hx) ((m.low _).mp hy))
  · intro x y hx hy h
    exact (m.inner hx hy h).trans (q.inner ((m.low _).mp hx) ((m.low _).mp hy)
      ((m.block hx hy).mp h))

theorem aa (ha : A k w a) (hb : A k w b) : p w a < p w b ↔ p v a < p v b := by
  rw [beforeA ha, beforeA ((m.anc _).mp ha), m.fixed ha, m.fixed hb]
theorem al (ha : A k w a) (e : s k w x = s k v y) :
    p w a < p w x ↔ p v a < p v y := by
  rw [beforeA ha, beforeA ((m.anc _).mp ha), m.fixed ha, e]
theorem la (ha : A k w a) (hx : L k w x) (hy : L k v y) (e : s k w x = s k v y) :
    p w x < p w a ↔ p v y < p v a := by
  rw [afterL ha hx, afterL ((m.anc _).mp ha) hy, m.fixed ha, e]
end Match
end P8.ZY
