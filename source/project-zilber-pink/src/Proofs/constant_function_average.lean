module
public import Proofs.cone_max_gaussian_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} (positive_valuation_set p)} (N : Finset (OnePoint (ZMod p)))

theorem constant_function_average (y : M.F) (s : OnePoint (ZMod p)) : fibonacci_map_zmod_p p N (fun _ => y) s = (N.card : ℝ≥0) • y := by
  have h := cone_translation_of_average N (z := fun _ => (0 : M.F)) (V := y) s (by simp [lipschitz_homomorphism_fiber_function.vanishing_of_constant_function N s])
  simpa [lipschitz_homomorphism_fiber_function.vanishing_of_constant_function N s] using h

theorem constant_function_average_equals_scaled_element (y : M.F) : cone_element_from_finset N (fun _ => y) = martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ ((N.card : ℝ≥0) • y) := by
  have H := cone_map_composition_cone_evaluation_decomposition N (fun _ => y)
  have hfin : (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) ((N.card : ℝ≥0) • y)).martingale_integrable := by
    unfold martingale_type_via_monotone_linear_growth.martingale_integrable
    rw [martingale_type_via_monotone_linear_growth.principal_norm_zero]
    exact ENNReal.zero_ne_top
  refine (H.antitone_eq_of_le hfin ?_).symm
  have hn : p_adic_norm_formula (cone_element_from_finset N fun _ => y) = (N.card : ℝ) * p_adic_norm_formula y := by
    unfold cone_element_from_finset
    rw [circumcenter_eq_via_one_point p _ _ (proportional_entries_from (K := positive_valuation_set p) p (OnePoint.infty))]
    have e := constant_function_average N y OnePoint.infty
    unfold fibonacci_map_zmod_p at e
    rw [e, norm_smul_nnreal]
    simp
  rw [martingale_type_via_monotone_linear_growth.energy_of_embedded, Finset.sum_const, Finset.card_map, hn,
    ← norm_sq_eq_sq_norm (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements (chain_threshold_structure.main_conclusion_under_induction (positive_valuation_set p) p) ((N.card : ℝ≥0) • y)), martingale_type_via_monotone_linear_growth.frame_distance_equality, bracket_group_invariant, inner_smul_right_normed_cone_structure, norm_sq_eq_sq_norm]
  simp only [nsmul_eq_mul, NNReal.coe_natCast]
  nlinarith [sq_nonneg ((N.card : ℝ) * p_adic_norm_formula y)]

end additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
