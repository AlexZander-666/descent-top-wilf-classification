import MGenerate
import Marginals

/- A specified last letter and an arbitrary set of required descent tops.
   Equality is implemented by the common index of two duplicate-free lists. -/
namespace P8
namespace M
open List
open Classical
noncomputable section

def rules (D : Labels) (r : Nat) : Rule :=
  fun x => if D x then .down else if x = r then .last else .free

def required (D : Labels) (r : Nat) (w : Word) : Prop := (∀ x, D x → T w x) ∧ Last w r

variable {D : Labels} {r n : Nat} {w : Word}

theorem honest_required (hw : IsPerm n w) (box : InBox n D)
    (lo : 1 ≤ r) (hi : r ≤ n) (out : ¬ D r) :
    Honest (rules D r) w ↔ required D r w := by
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨u,v,e⟩ := mem_iff_append.mp ((mem_box hw).mpr (box x hx))
      have k := h u x v e
      cases v with
      | nil => simp [rules,hx,fits] at k
      | cons y v =>
        rw [show rules D r x = .down by simp [rules,hx]] at k
        exact ⟨u,y,v,e,k⟩
    · obtain ⟨a,b,e⟩ := mem_iff_append.mp ((mem_box hw).mpr ⟨lo,hi⟩)
      have k := h a r b e
      have : b = [] := by simpa [rules,out,fits] using k
      subst b
      exact getLast?_eq_some_iff.mpr ⟨a,e⟩
  · rintro ⟨tops,last⟩ a x b e
    by_cases hx : D x
    · obtain ⟨u,y,v,eq,i⟩ := tops x hx
      rw [suffix_unique (perm_nd hw) e eq]
      simpa [rules,hx,fits] using i
    · by_cases hr : x = r
      · subst x
        obtain ⟨u,eq⟩ := getLast?_eq_some_iff.mp last
        rw [suffix_unique (perm_nd hw) e eq]
        simp [rules,out,fits]
      · simp [rules,hx,hr,fits]

def indexed (s : Bool) (box : InBox n D) (lo : 1 ≤ r) (hi : r ≤ n) (out : ¬ D r) :
    Fin (gen s (rules D r) n).length ≃ Fiber n (pat s) (required D r) := by
  have ok : ∀ z : Word, z ∈ gen s (rules D r) n ↔
      IsPerm n z ∧ Avoid z (pat s) ∧ required D r z := by
    intro z
    rw [gen_mem]
    exact and_congr_right (fun h => and_congr_right (fun _ => honest_required h box lo hi out))
  let f : Fin (gen s (rules D r) n).length → Fiber n (pat s) (required D r) :=
    fun i => ⟨_, (ok _).mp (get_mem _ i)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j e
    exact (gen_nd _ _ _).get_inj_iff.mp (congrArg Subtype.val e)
  · rintro ⟨z,h⟩
    obtain ⟨i,e⟩ := get_of_mem ((ok z).mpr h)
    exact ⟨i,Subtype.ext e⟩

end
end M

theorem marked : MarkedTarget := by
  intro n D r box lo hi out
  exact asEquip (((M.indexed false box lo hi out).symm.trans
    (finCongr (M.gen_length (M.rules D r) n))).trans (M.indexed true box lo hi out))

theorem joint : JointTarget := joint_of_marked marked
theorem both_marginals : MarginalsTarget := marginals joint
theorem marked_complement : ComplementPairTarget := other_pair both_marginals

end P8
