import Proofs.diophantine_size_bounds
import Proofs.local_height_approximation
import Proofs.degree_bound_growth_iterate

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds_3
open NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.geometric_height_bound_statements bounded_height_framework.height_bound_counting_lift.error_bound_with_log_factor

namespace main_number_theoretic_result

theorem main_result_24 (hL : product_formula_axiom) (h_extra_17 : distance_completeness.variety_covering_property) (h_growth_conditions : ampleness_implies_effective_property) (h_dual_derivations : derivations_existence_statement)
    (kahler_diff_rank : module_rank_equals_dimension) (height_with_unity_prepended : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (h_adjoin_norm_bound : adjoin_element_norm_bound_valuation_wronskian_derivation_main_2) (log_bounded : distance_completeness.log_bounded_on_divisor_complement)
    (h_intro_44 : proper_closed_generic_point_regularity) (symplectic_faithful : ideal_sheaf_finite_support_statement) (h_log_bounded : geometric_height_bound_statements.log_bounded_on_divisor_complement) {G₀ : ℕ → ℕ} {E : ℕ → ℕ → ℕ}
    (h_dichotomy_2 : simplified_dichotomy G₀)
    (hE : diophantine_approximation_bound_height_bound_roth_theorem (fun g n _ => E g n) fun g n d L => E g n * (d * (1 + Real.log d) ^ E g n + L)) :
    main_inequality_statement_diophantine_height_bounds_5 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := lift_implies_pair_of_implications.inverse_bounded hL h_extra_17 h_growth_conditions h_dual_derivations kahler_diff_rank height_with_unity_prepended h_adjoin_norm_bound log_bounded h_intro_44 symplectic_faithful h_log_bounded h_dichotomy_2
    (e := fun g _ => E g g) (err := fun g d L => E g g * (d * (1 + Real.log d) ^ E g g + L)) (fun g => hE g g)
    k V K A p Y W c hK hA hYW ε hε
  beta_reduce at hg
  generalize E g g = B at hg
  obtain ⟨Z, morphism_evaluation_at_points, h_combined_conditions⟩ := hg {B}
  refine ⟨B, Z, morphism_evaluation_at_points, fun def_index_map lambda_slope box_nat lift_p_exists h_main_goal inverse_in_a_prime h_extra_bound h_2l_le_w => ?_⟩
  obtain ⟨C, hC⟩ := h_combined_conditions def_index_map lambda_slope box_nat lift_p_exists h_main_goal inverse_in_a_prime h_extra_bound h_2l_le_w
  refine ⟨B * finrank ℚ k + max C 0, fun F _ _ _ P hP T j =>
    (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ B :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have l_pos := div_nonneg (log_discriminant_nonneg_height_bound_growth_estimates F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ B = u at hu ⊢
  have he : (B : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      B * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have index_membership := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu l_pos))
  rw [he, add_mul]
  linarith

end main_number_theoretic_result

theorem main_result_implication_holds : main_number_theoretic_result :=
  fun hL h_extra_17 h_growth_conditions h_dual_derivations kahler_diff_rank height_with_unity_prepended h_adjoin_norm_bound log_bounded h_intro_44 symplectic_faithful h_log_bounded _ h_dichotomy_2 h =>
    main_number_theoretic_result.main_result_24 hL h_extra_17 h_growth_conditions h_dual_derivations kahler_diff_rank height_with_unity_prepended h_adjoin_norm_bound log_bounded h_intro_44 symplectic_faithful h_log_bounded (E := error_bound_a_j) h_dichotomy_2 h

end bounded_height_framework.diophantine_height_bounds_3
