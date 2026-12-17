import Proofs.gaussian_sum_zmod_lift
import Proofs.lie_algebra_height_bound
import Proofs.scalar_block_matrices

set_option autoImplicit false
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation

structure composite_structure : Prop where
  h0 : quotient_ker_one_minus_sigma_mod_range
  h1 : main_conjugation_result
  n1 : height_bound_implications
  shift_two : range_el_three_inr
  nz : hypothesis_bundle_lie_algebra_height_and_submodule
  p1 : poly_q
  pow_four_le_two_pow : least_value_vanishing
  rel : definable_lattice_transfer
  q_bracket_bound : bad_prime_condition
  ev_negation_identity : bounded_rational_combination
  replicate_row_bounded : replicate_row_bounded_scaling
  period_domain_implies_product_expansion : universal_product_expansion_holds
  fromBlocks_2 : product_structure_property
  pt : embedding_existence_property
  dg : height_transfer_under_map
  c1 : zero_sum_existence
  c2 : main_rank_bound
  lie_submodule_bound_2 : lie_submodule_bound
  beta : lie_algebra_height_and_submodule.character_exponential_field_bound

theorem ext_structure_implies_property (x : Ext) (h : composite_structure) : bounded_degree_universal_property :=
  ext_hypotheses_imply_nilpotency_bound x h.h0 h.h1 h.replicate_row_bounded h.beta h.c2 (ext_element_satisfies_normalizer_membership x) (ext_lie_algebra_height_and_submodule x) h.lie_submodule_bound_2 (trivial_base_result x h.h0 h.h1 h.n1 h.period_domain_implies_product_expansion h.fromBlocks_2 h.pt h.dg
    (nat_literal_bound h.h0 h.h1 h.n1 h.shift_two h.nz h.pow_four_le_two_pow (pm_identity h.h1 h.p1 h.q_bracket_bound) h.ev_negation_identity h.rel) (ext_implies_bounded_coefficient_existence x) (ext_implies_group_action_axioms x) h.c1)

theorem ext_has_property (x : Ext) : equal_rank_and_conjugation := ext_implies_equal_rank_conjugation x (ext_lie_algebra_height_and_submodule x)

end theta_series_lie_algebra.lie_algebra_height_and_submodule
