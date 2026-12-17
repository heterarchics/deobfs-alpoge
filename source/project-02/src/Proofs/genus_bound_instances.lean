import Proofs.heights_main_conjunction
import Proofs.valuation_lift_fiber

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open height_bound_conjectures_2 Module resolution_approximation_system.divisor_chart_data

theorem jensen_bihomomorphism : algebraic_integer_height_bound_hahn_series_main_theorems :=
  have pull := differential_operator_structure.theorem_chain_1_holds integral_covering_and_lifting.coefficient_bundle.canonical_chain
  seq_elem.height_bound_from_auxiliary_prop_2 differential_operator_structure.valuation_ideal_quotient_finite
    (seq_elem.finite_place_implication pull differential_operator_structure.number_field_subalgebra_existence_subalgebra_extension_existence_3 seq_elem.inverse_integral_elem seq_elem.clear)
    (seq_elem.infinite_place_chain pull differential_operator_structure.complex_analytic_subalgebra_exists differential_operator_structure.evaluation_uniqueness_in_small_ball differential_operator_structure.log_valuation_sum_property_holds seq_elem.clear)

theorem genus_g_bound_extension_instance (hG : derivation_interpolation_data.main_structure) (hE : valuation_order_extension_property) : genus_g_bound_extension := by
  intro g n d ε B hg h F E _ _ _ _ _ P σ S hd hgen hS m hm
  obtain ⟨j, hj⟩ := (hG.valuation_subring_coatom_2 F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.pair_existence_statement_theorem F P j hj
  have := resolution_approximation_system.divisor_data.quotient_finite_dim_over_base hG.cells F _ _ I hA h0
  obtain ⟨i, j', L, χ, -, frame_derivative_formula, hk⟩ := injective_lift_with_vanishing hG hE σ hj hI
  have sieve_nonzero_cond : differential_operator_structure.order_gap_property g (valuation_adjoin_subalgebra j') := by
    rw [L.ring, ← hgen]
    exact (seq_elem.alg_implication hG.cells differential_operator_structure.valuation_ideal_quotient_finite F E _ 0 _ Fin.elim0 hA.2).1
  have key := jensen_bihomomorphism E g n m _ χ _ hg hm sieve_nonzero_cond (approximation_bound_with_base_extension differential_operator_structure.valuation_ideal_quotient_finite L.ring hA.2.1 hk
    (h F P j I S hd hgen ((pair_extension_existence_under_hypotheses hG hE F P E).1 n σ).symm hj hI hS))
  rw [σ.divisor, hG.height_equality_condition_holds E σ.C σ.x j' n m σ.y χ _ L.above hm frame_derivative_formula]
  refine fun η θ hη hθ hfin => (key η θ hη hθ hfin).trans ?_
  have hr : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have h_aux_3 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h1 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [h_aux_3, bound, bound]
  nlinarith [mul_le_mul_of_nonneg_left hr h1]

theorem main_theorem_20 : large_prop_bundle → derivation_interpolation_data.main_structure → derivation_interpolation_data.valuation_subring_axioms → genus_g_bound_extension := fun s hG _ =>
  genus_g_bound_extension_instance hG (s.alg_indep_valuation_order hG.tocone_hypotheses (s.h_adjoin_valuation hG.tocone_hypotheses))

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
