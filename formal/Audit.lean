import Marginals
#check P8.Word
#print axioms P8.Word
#check P8.Labels
#print axioms P8.Labels
#check P8.IsPerm
#print axioms P8.IsPerm
#check P8.InBox
#print axioms P8.InBox
#check P8.SameOrder
#print axioms P8.SameOrder
#check P8.Avoid
#print axioms P8.Avoid
#check P8.T
#print axioms P8.T
#check P8.U
#print axioms P8.U
#check P8.Last
#print axioms P8.Last
#check P8.Equip
#print axioms P8.Equip
#check P8.Fiber
#print axioms P8.Fiber
#check P8.SameDistribution
#print axioms P8.SameDistribution
#check P8.DT
#print axioms P8.DT
#check P8.AB
#print axioms P8.AB
#check P8.big
#print axioms P8.big
#check P8.Together
#print axioms P8.Together
#check P8.leftPattern
#print axioms P8.leftPattern
#check P8.rightPattern
#print axioms P8.rightPattern
#check P8.MarkedTarget
#print axioms P8.MarkedTarget
#check P8.JointTarget
#print axioms P8.JointTarget
#check P8.MarginalsTarget
#print axioms P8.MarginalsTarget
#check P8.compl
#print axioms P8.compl
#check P8.ComplementTarget
#print axioms P8.ComplementTarget
#check P8.ComplementPairTarget
#print axioms P8.ComplementPairTarget
#check P8.ZhangZhaoTarget
#print axioms P8.ZhangZhaoTarget
#check P8.ZhouZangYanTarget
#print axioms P8.ZhouZangYanTarget
#check P8.Exact
#print axioms P8.Exact
#check P8.SeparationTarget
#print axioms P8.SeparationTarget
#check P8.ClassificationTarget
#print axioms P8.ClassificationTarget
#check P8.mem_box
#print axioms P8.mem_box
#check P8.comp_perm
#print axioms P8.comp_perm
#check P8.comp_comp
#print axioms P8.comp_comp
#check P8.reverse_cmp
#print axioms P8.reverse_cmp
#check P8.comp_order
#print axioms P8.comp_order
#check P8.comp_avoid
#print axioms P8.comp_avoid
#check P8.comp_stat
#print axioms P8.comp_stat
#check P8.eq_sym
#print axioms P8.eq_sym
#check P8.eq_trans
#print axioms P8.eq_trans
#check P8.reflSet
#print axioms P8.reflSet
#check P8.refl_in
#print axioms P8.refl_in
#check P8.refl_twice
#print axioms P8.refl_twice
#check P8.comp_pred
#print axioms P8.comp_pred
#check P8.comp_fiber
#print axioms P8.comp_fiber
#check P8.complement
#print axioms P8.complement
#check P8.dt_sym
#print axioms P8.dt_sym
#check P8.dt_trans
#print axioms P8.dt_trans
#check P8.dt_refl
#print axioms P8.dt_refl
#check P8.other_pair
#print axioms P8.other_pair
#check P8.fin_le
#print axioms P8.fin_le
#check P8.fin_eq
#print axioms P8.fin_eq
#check P8.separated
#print axioms P8.separated
#check P8.pairs
#print axioms P8.pairs
#check P8.classification_of_inputs
#print axioms P8.classification_of_inputs
#check P8.asEquip
#print axioms P8.asEquip
#check P8.asEquiv
#print axioms P8.asEquiv
#check P8.finite_fiber
#print axioms P8.finite_fiber
#check P8.cancel
#print axioms P8.cancel
#check P8.balanced
#print axioms P8.balanced
#check P8.reshape
#print axioms P8.reshape
#check P8.split_fiber
#print axioms P8.split_fiber
#check P8.exclude
#print axioms P8.exclude
#check P8.top_mem
#print axioms P8.top_mem
#check P8.not_last
#print axioms P8.not_last
#check P8.vacuous
#print axioms P8.vacuous
#check P8.partialT
#print axioms P8.partialT
#check P8.invert
#print axioms P8.invert
#check P8.joint_of_marked
#print axioms P8.joint_of_marked
#check P8.suffix_unique
#print axioms P8.suffix_unique
#check P8.ascent_rule
#print axioms P8.ascent_rule
#check P8.stats
#print axioms P8.stats
#check P8.same_stats
#print axioms P8.same_stats
#check P8.recombine
#print axioms P8.recombine
#check P8.marginals
#print axioms P8.marginals
#check P8.joint_TU
#print axioms P8.joint_TU
#check P8.reduction
#print axioms P8.reduction
example : P8.ComplementTarget := P8.complement
example : P8.MarkedTarget → P8.JointTarget := P8.joint_of_marked
example : P8.JointTarget → P8.MarginalsTarget := P8.marginals
example : P8.MarginalsTarget → P8.ComplementPairTarget := P8.other_pair
example : P8.MarkedTarget → P8.ZhangZhaoTarget → P8.ZhouZangYanTarget →
    P8.SeparationTarget → P8.ClassificationTarget := P8.reduction
