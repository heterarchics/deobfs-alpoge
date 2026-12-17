module
public import Proofs.galois_approximation_isometry
public import Proofs.bracket_convexity_bound
public import Proofs.midpoint_variance_bounds
public import Proofs.lattice_eval_orthogonal

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L}

theorem bilinear_form_vanishes_on_special_pair (p : transcendental_witness L) {u x : h.W.M.F} (hu : field_surj_onto h u) (hx : field_surj_onto h x) :
    codimension_irreducible_component_dimension_3 (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) u x = 0 := by
  have hu0 := hu.F_map_mean_zero
  have hx0 := hx.F_map_mean_zero
  have hiso := hu.lift_map_ring_equiv_compat (field_isometry_holds h) p hx
  have hb := ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).inner_product_and_distance_inequality u x).2 ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one x) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).g_lipschitz_and_bilinear_bound x x).2.1
  rw [(h.valuation_subring_from_prime_ideal_valuation_galois_descent p).dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve hu0, zero_component_implies_identity_additive_combinatorics_sieve hx0, dist_comm, hiso, normed_smul_metric_space.dist_sq_expansion_normed_cone_structure] at hb
  have hnn := difference_nonneg (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hu0 hx0
  unfold codimension_irreducible_component_dimension_3 at hnn ⊢
  linarith

theorem bilinear_form_inequality_under_conjugation (p : transcendental_witness L) {x x' T T' Λ : h.W.M.F} (hx : field_surj_onto h x) (hx' : field_surj_onto h x')
    (hT : field_surj_onto h T) (hT' : field_surj_onto h T') (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair T T') (he : x ⊞₂ T = x' ⊞₂ T)
    (hkx : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate T T' x') (g_iterated_bound : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate T T' Λ) (hΛ : Λ.step_mean = 0) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b Λ ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one x) ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b Λ ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one x') := by
  have hx0 := hx.F_map_mean_zero
  have h_log_height_nonneg := hx'.F_map_mean_zero
  have valuation_subring_integral := hT.F_map_mean_zero
  have h_prod_measure := hT'.F_map_mean_zero
  have hd := bilinear_form_vanishes_on_special_pair p hT hx
  have h1 := bump_function_inequality (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hΛ hx0 valuation_subring_integral
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero, he] at h1
  have hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate T T' (x' ⊞₂ T) := h_le_two_s_minus_t.between_add_closed hkx h_le_two_s_minus_t.mirror_point_n
  have hip : fin_sum_inclusion (x' ⊞₂ T) T' + fin_sum_inclusion (x' ⊞₂ T) T = 0 := by
    have := (h_le_two_s_minus_t.bilinear_form_tau_equivalence (x' ⊞₂ T)).1 hk
    linarith
  have hm : (x' ⊞₂ T).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h_log_height_nonneg, valuation_subring_integral, add_zero]
  have hsum : T' ⊞₂ T = 0 := h_le_two_s_minus_t.symm
  have h2 := bilinear_inequality_via_isometry (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) hm h_prod_measure valuation_subring_integral hΛ hsum (hT'.scaled_distance_on_predicate_elements (field_isometry_holds h) p hT) hip
  rw [h_le_two_s_minus_t.between_add_n_identity hkx] at h2
  have h_condition_4 := (h_le_two_s_minus_t.bilinear_form_tau_equivalence Λ).1 g_iterated_bound
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
