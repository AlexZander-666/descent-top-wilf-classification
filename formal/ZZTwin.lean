import ZZLift

/-! Match the complete deletion histories. Matching is total in both directions,
    and determinism for both deletion and insertion makes it the graph of a bijection. -/

namespace P8.ZZ
open List

inductive Twin (d d' : Bool) : Nat → Blocks → Blocks → Blocks → Blocks → Prop where
  | base : Twin d d' 0 [] [] [] []
  | next {n F G F' G' L R L' R' a} :
      Move n d F G a L R → Move n d' F' G' a L' R' →
      Twin d d' n L R L' R' → Twin d d' (n+1) F G F' G'

variable {d d' b : Bool} {n : Nat} {F G L R F' G' L' R' : Blocks}

theorem Twin.swap (h : Twin d d' n F G F' G') : Twin d' d n F' G' F G := by
  induction h with
  | base => exact .base
  | next p q _ ih => exact .next q p ih

theorem Twin.unique (h : Twin d d' n F G F' G') (e : Valid d n F G)
    (k : Twin d d' n F G L R) : F' = L ∧ G' = R := by
  induction h generalizing L R with
  | base =>
    cases k
    exact ⟨rfl,rfl⟩
  | next p q t ih =>
    cases k with
    | next p' q' t' =>
      obtain ⟨rfl,rfl,rfl⟩ := move_det p p' e rfl rfl
      obtain ⟨a,b⟩ := ih (p.valid.mp e) t'
      exact move_inj q q' rfl a b

theorem Twin.tops (h : Twin d (!d) n F G F' G') (e : Valid d n F G)
    (e' : Valid (!d) n F' G') (x : Nat) :
    Has b (F ++ G) x ↔ Has (!b) (F' ++ G') x := by
  induction h with
  | base => simp
  | next p q _ ih =>
    have l := p.valid.mp e
    have r := q.valid.mp e'
    rw [p.tops l,q.tops r,ih l r,adds_flip]

theorem twin_exists (e : Valid d n F G) :
    ∃ F' G', Twin d (!d) n F G F' G' ∧ Valid (!d) n F' G' ∧
      F'.length = F.length ∧ G'.length = G.length := by
  induction n generalizing F G with
  | zero =>
    obtain ⟨p,f,g,_⟩ := e
    have empty := p.length_eq
    have zero : F.flatten ++ G.flatten = [] := eq_nil_of_length_eq_zero (by simpa using empty)
    obtain ⟨l,r⟩ := append_eq_nil_iff.mp zero
    have ef := full_flat f l
    have eg := full_flat g r
    subst F G
    exact ⟨_,_,.base,by simp [Valid,IsPerm,Free,Mono],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,L,R,p⟩ := decompose e
    obtain ⟨L',R',h,k,u,v⟩ := ih (p.valid.mp e)
    obtain ⟨F',G',q,f,g⟩ := move_lift p k u v
    exact ⟨_,_,.next p q h,q.valid.mpr k,f,g⟩

end P8.ZZ
