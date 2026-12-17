import Mathlib
import Proofs.place_valuation_weight
import Proofs.bivariate_poly_grid
import Proofs.weighted_binomial_substitution

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open Polynomial Height

theorem C.small_height_null_vector_main : compatible_valuation_family_structure.small_height_null_vector := by
  intro L ι κ _ _ _ row J c left_kernel_of_one_minus_eps hR hc h_pair_elim
  obtain ⟨c', hc', hk, hh⟩ := small_height_null_vector row J left_kernel_of_one_minus_eps hR ⟨c, hc, h_pair_elim⟩
  refine ⟨c', hc', hk, hh.trans ?_⟩
  have h1 := C.symmetric_positive_definite_imag.log_factorial_le_sq_bivariate_transform_construction (Fintype.card κ)
  have h0 : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  linarith

theorem C.restricted_subgroup_degree_bound_result : compatible_valuation_family_structure.pigeonhole_height_bound_height_comparison_framework := by
  intro L _ _ m M U product_finite_type Z h_transcendental_cond h_top_val_eq_one hU morphism_evaluation_at_points hcard
  obtain ⟨search_witness, h_poly_comb_prop, h⟩ := pigeonhole_height_bound_height_comparison_framework h_transcendental_cond hU Z (fun z hz => (morphism_evaluation_at_points z hz).1) (fun z hz => (morphism_evaluation_at_points z hz).2) hcard
  exact ⟨search_witness, h_poly_comb_prop, fun z hz h_z_bounded => by simpa using h z hz h_z_bounded⟩

theorem C.rational_substitution_lift_main : compatible_valuation_family_structure.existence_of_good_step := by
  intro L _ m E G B₀ B₁ h_second_bound B₁' hG h0 h1 k_nonneg h_coeff_eq_10
  obtain ⟨H, hH, aeval_height_bound_height_valuation_bounds⟩ := existence_of_good_step hG B₀ B₁ h_second_bound B₁' h0 h1 k_nonneg h_coeff_eq_10
  refine ⟨H, hH, fun x y hx hy => ?_⟩
  have kernel_nonzero : B₁.eval x ^ m * B₁'.eval y ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  show evalEval x y H = 0 ↔ evalEval (B₀.eval x / B₁.eval x) (h_second_bound.eval y / B₁'.eval y) G = 0
  rw [aeval_height_bound_height_valuation_bounds x y hx hy, mul_eq_zero, or_iff_right kernel_nonzero]

theorem C.factorization_and_bad_fiber_bound_main : compatible_valuation_family_structure.monomial_decomposition := by
  intro L _ m relation_data_fast_growing_bounds_algebraic height_product_bound height_product_bound_height_invariance_and_dependence
  obtain ⟨⟨F, hcard, hF, -, -, hcov, h_separation_3⟩, ⟨S, hS, filtered_set_2⟩, -⟩ := monomial_decomposition height_product_bound height_product_bound_height_invariance_and_dependence
  refine ⟨⟨F, hcard, fun z hz => ?_, fun product_finite_type h_transcendental_cond => ⟨(hF product_finite_type h_transcendental_cond).2.1, fun Z morphism_evaluation_at_points h1 h2 hc =>
    h_separation_3 product_finite_type h_transcendental_cond Z (fun z hz => morphism_evaluation_at_points z (Finset.mem_coe.mp hz)) h1 h2 hc⟩⟩, S, hS,
    fun x hx h0 => hx (filtered_set_2 x h0)⟩
  obtain ⟨f, hf, hzf⟩ := Set.mem_iUnion₂.mp (hcov (show z ∈ bivariate_zero_set relation_data_fast_growing_bounds_algebraic from hz))
  exact ⟨f, hf, hzf⟩

end height_comparison_framework
