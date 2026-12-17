module
public import Proofs.valuation_height_framework
public import Proofs.height_growth_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField Height Module MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties bounded_height_framework.height_bound_counting_lift
  bounded_height_framework.height_bound_counting_lift.derivation_vanishing_height_bounds

namespace lift_preserves_counting_bounds_height_bound_counting_lift_3

theorem lift_preserves_property_one {G G' : ℕ → ℕ} (hL : Lift G G') (hS : orbit_height_bound.auxiliary_polynomial_construction_parametrized_height_bounds_2 G)
    (hV : height_bound_G_variant G) : counting_bound_product_form G' := by
  intro g P T m f h_witness_75 h_extra_hypothesis_5 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := degree_submodule hS h_witness_75 hind
  obtain ⟨g', hg', hgg', h_g_le_2⟩ := exists_doubling_bound hL.1 g
  have filter_eval_clear_denominator : m ≤ g := by have := h_witness_75.2.1; omega
  obtain ⟨e1, e2, -, -, main_implication_chain_main_implication_chains_2, nonzero_weight_existence_main_implication_chains_2⟩ := sequence_selector_def (d := finrank ℚ F) hL filter_eval_clear_denominator hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (eval_vanishes_monotone e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (pair_degree_monotone hgg' h_witness_75) h_extra_hypothesis_5
      (fun i => poly_degree_monotone_algebraic_independence_bounding h_g_le_2 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (eval_vanishes_monotone e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := lower_bound_quadratic hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (linear_bound_propagation (G' g) hA (pair_quadratic_form_nonneg P y) hX hY (by exact_mod_cast main_implication_chain_main_implication_chains_2)).trans ?_
  have l_pos := log_discriminant_nonneg_lift_growth_bounds F
  have h_growth_bound_7 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast nonzero_weight_existence_main_implication_chains_2
  have h7 := mul_le_mul_of_nonneg_right h_growth_bound_7 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have z_sub_x_ne_zero : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le l_pos
  nlinarith

theorem lift_preserves_property_lift_preserves_height_bound_3_3 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : orbit_height_bound.auxiliary_polynomial_construction_parametrized_height_bounds_2 G)
    (hV : height_bound_mL_over_d_variant G) : counting_bound_ratio_form G' := by
  intro g P T m f h_witness_75 h_extra_hypothesis_5 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := degree_submodule hS h_witness_75 hind
  obtain ⟨g', hg', hgg', h_g_le_2⟩ := exists_doubling_bound hL.1 g
  have filter_eval_clear_denominator : m ≤ g := by have := h_witness_75.2.1; omega
  obtain ⟨-, -, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains, main_implication_chain_main_implication_chains_2, nonzero_weight_existence_main_implication_chains_2⟩ := sequence_selector_def (d := finrank ℚ F) hL filter_eval_clear_denominator hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (eval_vanishes_monotone (show G (2 * g) ≤ shifted_bound_function_algebraic_independence_bounding G' g (finrank ℚ F) from eval_rename_sum_inr_eq_aeval_map) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (pair_degree_monotone hgg' h_witness_75) h_extra_hypothesis_5
      (fun i => poly_degree_monotone_algebraic_independence_bounding h_g_le_2 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (eval_vanishes_monotone (show shifted_bound_function_algebraic_independence_bounding G g' (finrank ℚ F) ≤ shifted_bound_function_algebraic_independence_bounding G' g (finrank ℚ F) from bounded_rational_projection_with_lifting_main_implication_chains) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := lower_bound_quadratic hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (linear_bound_propagation (G' g) hA (pair_quadratic_form_nonneg P y) hX hY (by exact_mod_cast main_implication_chain_main_implication_chains_2)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (log_discriminant_nonneg_lift_growth_bounds F) (Nat.cast_nonneg _)
  have h_growth_bound_2 : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast main_implication_chain_main_implication_chains_2
  have h_growth_bound_7 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast nonzero_weight_existence_main_implication_chains_2
  have h7 := mul_le_mul_of_nonneg_right h_growth_bound_2 hd
  nlinarith

end lift_preserves_counting_bounds_height_bound_counting_lift_3

theorem main_theorem_31 : lift_preserves_counting_bounds_height_bound_counting_lift_3 := fun _ _ hL hS => ⟨lift_preserves_counting_bounds_height_bound_counting_lift_3.lift_preserves_property_one hL hS, lift_preserves_counting_bounds_height_bound_counting_lift_3.lift_preserves_property_lift_preserves_height_bound_3_3 hL hS⟩

end bounded_height_framework.height_bound_valuation_framework
