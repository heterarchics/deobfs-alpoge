module

public import Proofs.depth_valuation_convergence
public import Proofs.local_solution_degree_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)
@[reducible] def local_form_existence : cone_framework R where
  X := S.X
  smul_add_2 g x y := Subtype.ext (S.action_preserves_addition_witness_weighted_valuation g x.1 y.1)
  smul_commute g t x := Subtype.ext (S.action_preserves_smul g t x.1)
  smul_invariant_pairing g x y := S.action_preserves_inner_product_witness_weighted_valuation g x.1 y.1
  D := S.D
  depth_nonnegative := S.depth_nonnegative
  D_smul_scaling := S.D_smul_scaling
  depth_group_action_invariant := S.depth_group_action_invariant
  depth_lower_semicontinuous := S.depth_lower_semicontinuous
  bdd := S.bounded_function_subalgebra
  clip := S.is_unit_dilation
  clip_bdd_bound a x := S.scaled_rep_in_bounded_set a x.1 x.2
  depth_truncation_nonincreasing := S.depth_truncation_nonincreasing
  flow_decreases_measure := S.flow_decreases_measure
  flow_tendsto_to_point := S.flow_tendsto_to_point
  bdd_smul _ t _ h := specialized_witness_weighted_valuation_3.smul h t
  κ := S.κ
  kappa_pos_2 := S.kappa_pos_2
  K := S.K
  K_is_combination := S.K_is_combination
  K_embedding_invariance := S.K_embedding_invariance
  K_scalar_compatibility := S.K_scalar_compatibility
  K_equivalence_invariance := S.K_equivalence_invariance
  K_update_invariance := S.K_update_invariance
  K_single_degree_bound := S.K_single_degree_bound
  B 𝔭 := (S.var_selector 𝔭).B
  ν 𝔭 := (S.var_selector 𝔭).ν
  eval_right_branch 𝔭 := (S.var_selector 𝔭).eval_right_branch
  nu_equivariant _ g x h := (S.f_is_additive h).nu_equivariant g x
  lipschitz_2 _ x y h := (S.f_is_additive h).lipschitz_2 x y
  dist_eq_norm_origin _ x h := (S.f_is_additive h).dist_eq_norm_origin x
  b_is_additive _ x h := (S.f_is_additive h).b_is_additive x
  b_at_zero_is_zero_restricted_product_l2_action _ x h := (S.f_is_additive h).b_at_zero_is_zero_restricted_product_l2_action x
  b_scalar_linearity _ t x p h := (S.f_is_additive h).b_scalar_linearity t x p
  h_b_invariant _ g x p h := (S.f_is_additive h).h_b_invariant g x p
  bilinear_form_difference_bound_restricted_product_l2_action _ x y p q h := (S.f_is_additive h).bilinear_form_difference_bound_restricted_product_l2_action x y p q
  inner_product_inequality _ x z h := (S.f_is_additive h).inner_product_inequality x z
  dist_sq_bound _ x p h := (S.f_is_additive h).dist_sq_bound x p
  col := S.depth_subadditivity
  uniform_distance_bound_via_products := S.uniform_distance_bound_via_products
end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions
