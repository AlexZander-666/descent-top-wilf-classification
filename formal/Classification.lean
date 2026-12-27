import Transport

/-! Assembly of all five classes and the converse from exact separating counts. -/
namespace P8

theorem fin_le {i j : Nat} (f : Fin i → Fin j) (g : Fin j → Fin i)
    (h : ∀ a, g (f a) = a) : i ≤ j := by
  have nd : ((List.finRange i).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ (List.nodup_finRange i)
    intro a b ne e
    exact ne (by simpa [h] using congrArg g e)
  have le := nd.length_le_of_subset (l₂ := List.finRange j) (fun x _ => List.mem_finRange x)
  simpa using le

theorem fin_eq {i j : Nat} : Equip (Fin i) (Fin j) → i = j := by
  rintro ⟨f,g,h,k⟩
  exact Nat.le_antisymm (fin_le f g h) (fin_le g f k)

theorem separated (sep : SeparationTarget) {p q : Word} (hp : IsPerm 4 p)
    (hq : IsPerm 4 q) (e : DT p q) : Together p q := by
  apply Classical.byContradiction
  intro different
  obtain ⟨n,S,i,j,_,_,box,ne,a,b⟩ := sep p q hp hq different
  exact ne (fin_eq (eq_trans (eq_sym a) (eq_trans (e n S box) b)))

theorem pairs (h : MarginalsTarget) (z : ZhangZhaoTarget) (y : ZhouZangYanTarget)
    {p q : Word} : Together p q → DT p q := by
  rintro (rfl|⟨g,hg,hp,hq⟩)
  · exact dt_refl _
  have star : ∃ r, ∀ x ∈ g, DT r x := by
    simp only [big, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · refine ⟨[1,2,4,3],fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl
      · exact dt_refl _
      · exact z.2
    · refine ⟨[2,4,1,3],fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl
      · exact y.2.2
      · exact dt_refl _
    · refine ⟨[2,1,4,3],fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl
      · exact dt_refl _
      · exact z.1
    · refine ⟨[2,3,1,4],fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl
      · exact dt_refl _
      · exact h.1
    · refine ⟨[3,1,4,2],fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact dt_trans y.1 (dt_sym (other_pair h))
      · exact dt_refl _
      · exact y.1
      · exact y.2.1
  obtain ⟨r,hr⟩ := star
  exact dt_trans (dt_sym (hr p hp)) (hr q hq)

theorem classification_of_inputs (h : MarginalsTarget) (z : ZhangZhaoTarget)
    (y : ZhouZangYanTarget) (s : SeparationTarget) : ClassificationTarget :=
  fun _ _ hp hq => ⟨separated s hp hq, pairs h z y⟩

end P8
