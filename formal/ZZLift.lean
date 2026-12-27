import ZZUnique

namespace P8.ZZ
open List
variable {d b : Bool} {n : Nat} {F G L R F' G' L' R' : Blocks} {a : Action}

theorem split_len (h : L.length = F.length + G.length) :
    ∃ U V : Blocks, L = U ++ V ∧ U.length = F.length ∧ V.length = G.length := by
  refine ⟨L.take F.length,L.drop F.length,(take_append_drop _ _).symm,?_,?_⟩
  · rw [length_take]; omega
  · rw [length_drop]; omega

theorem read_pack (w : Word) (e : Full F) (h : F.length = (pack w).length) :
    ∃ z, F = pack z ∧ z.isEmpty = w.isEmpty := by
  cases w with
  | nil =>
    simp [pack] at h
    exact ⟨[],h,rfl⟩
  | cons y w =>
    cases F with
    | nil => simp [pack] at h
    | cons z F =>
      simp [pack] at h
      have hz := (full_cons.mp e).1
      subst F
      cases z with
      | nil => contradiction
      | cons x z => exact ⟨x :: z,rfl,rfl⟩

theorem move_lift (h : Move n d F G a L R) (e : Valid (!d) n L' R')
    (f : L'.length = L.length) (g : R'.length = R.length) :
    ∃ F' G', Move n (!d) F' G' a L' R' ∧
      F'.length = F.length ∧ G'.length = G.length := by
  have hl := e.2.1
  have hr := e.2.2.1
  cases h with
  | cut d P Q G l r =>
    rw [length_append] at g
    obtain ⟨Q',G',rfl,hq,hg⟩ := split_len g
    have eq : L'.length = P.length + (pack r ++ pack l).length := by
      simp only [length_append] at *
      omega
    obtain ⟨P',S,rfl,hp,hs⟩ := split_len eq
    rw [length_append] at hs
    obtain ⟨A,B,rfl,ha,hb⟩ := split_len hs
    obtain ⟨ea,eb⟩ := full_append.mp (full_append.mp hl).2
    obtain ⟨l',rfl,el⟩ := read_pack r ea ha
    obtain ⟨r',rfl,er⟩ := read_pack l eb hb
    rw [← append_assoc]
    have tag : cutTag d P Q l r = cutTag (!d) P' Q' l' r' := by
      cases d <;> simp [cutTag,hp,hq,el,er]
    rw [tag]
    exact ⟨_,_,.cut _ _ _ _ _ _,by simp [hp,hq],hg⟩
  | first F G r =>
    rw [length_append,Nat.add_comm] at g
    obtain ⟨G',A,rfl,hg,ha⟩ := split_len g
    obtain ⟨z,rfl,ez⟩ := read_pack r (full_append.mp hr).2 ha
    rw [← ez]
    exact ⟨_,_,.last _ _ _,f,by simp [hg]⟩
  | last F G r =>
    rw [length_append,Nat.add_comm] at g
    obtain ⟨A,G',rfl,ha,hg⟩ := split_len g
    obtain ⟨z,rfl,ez⟩ := read_pack r (full_append.mp hr).1 ha
    rw [← ez]
    exact ⟨_,_,.first _ _ _,f,by simp [hg]⟩

end P8.ZZ
