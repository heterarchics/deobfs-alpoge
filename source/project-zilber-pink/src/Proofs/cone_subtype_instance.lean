module

public import Proofs.depth_weighted_convergence
public import Proofs.zeta_function_locality

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
@[reducible] def choose_bounded_ideal_data : cone_framework R where
  X := S.X
  smul_add_distributive g x y := Subtype.ext (S.action_distributes_over_binary_op g x.1 y.1)
  smul_commute g t x := Subtype.ext (S.action_preserves_smul g t x.1)
  smul_preserves_distance g x y := S.action_preserves_pairing_witness_weighted_valuation g x.1 y.1
  D := S.D
  D_nonneg_witness_weighted_valuation := S.D_nonneg_witness_weighted_valuation
  D_smul_eq := S.D_smul_eq
  depth_group_smul_eq := S.depth_group_smul_eq
  D_lower_semicontinuous := S.D_lower_semicontinuous
  bdd := S.bounded_on
  clip := S.is_rat_trunc
  clip_bdd_bound a x := S.scaled_action_maps_to_scaled_set a x.1 x.2
  trunc_D_le := S.trunc_D_le
  truncation_op_monotone := S.truncation_op_monotone
  trunc_tendsto := S.trunc_tendsto
  bdd_smul _ t _ h := specialized_witness_weighted_valuation_3.smul h t
  κ := S.κ
  kappa_pos_2 := S.kappa_pos_2
  K := S.K
  K_operator_as_linear_combination := S.K_operator_as_linear_combination
  entropy_invariant_under_embedding_reindex := S.entropy_invariant_under_embedding_reindex
  entropy_scalar_mul_commutes := S.entropy_scalar_mul_commutes
  entropy_local_equivalence_invariance := S.entropy_local_equivalence_invariance
  entropy_update_invariance := S.entropy_update_invariance
  entropy_single_family_bound := S.entropy_single_family_bound
  B 𝔭 := (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).B
  ν 𝔭 := (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).ν
  eval_right_branch 𝔭 := (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).eval_right_branch
  nu_equivariant _ g x h := (S.f_prime_additive h).nu_equivariant g x
  lipschitz_2 _ x y h := (S.f_prime_additive h).lipschitz_2 x y
  dist_eq_norm_origin _ x h := (S.f_prime_additive h).dist_eq_norm_origin x
  bilinear_form_is_continuous _ x h := (S.f_prime_additive h).bilinear_form_is_continuous x
  bilinear_form_vanishes_at_origin _ x h := (S.f_prime_additive h).bilinear_form_vanishes_at_origin x
  b_scales_linearly _ t x p h := (S.f_prime_additive h).b_scales_linearly t x p
  h_b_invariant _ g x p h := (S.f_prime_additive h).h_b_invariant g x p
  bilinear_lipschitz_bound _ x y p q h := (S.f_prime_additive h).bilinear_lipschitz_bound x y p q
  inner_product_inequality_bound _ x z h := (S.f_prime_additive h).inner_product_inequality_bound x z
  dist_sq_bound _ x p h := (S.f_prime_additive h).dist_sq_bound x p
  col := S.depth_weighted_sum_subadditivity
  finite_product_vn_bound := S.finite_product_vn_bound
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
