module
public import Proofs.lift_transfer_height
public import Proofs.filtered_variable_polynomial

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.integral_closure_condition_integral_closure_valuation_correspondence bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle System
open Fintype (card)

namespace growth_composition_bounds

open bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle.filtered_polynomial_evaluation

theorem growth_lower_bound_growth_composition_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n d : ℕ) : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
  (by nlinarith [Nat.zero_le n, Nat.zero_le d] : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans ((quadratic_le_self_power (n + d)).trans (hG.2 (n + d)))

theorem lift_composition_bound_growth_composition_bounds {G G' : ℕ → ℕ} (hG : Lift G G') (n d : ℕ) : G (G (4 * (n + 1) ^ 2 + d)) ≤ G' (n + d) :=
  (hG.1.1 (hG.1.1 (growth_lower_bound_growth_composition_bounds hG.1 n d))).trans (lift_triple_iterate_bound hG _)

theorem fraction_inequality_bound_growth_composition_bounds {n g : ℕ} (hg : 4 * (n + 1) ^ 2 ≤ g) {T : ℝ} (hT : 0 ≤ T) :
    1 / ((g : ℝ) + 1) * (n * T) ≤ 1 / ((n : ℝ) + 1) * T := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (n : ℝ) * (n + 1) ≤ (g : ℝ) + 1 := by
    have : ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hg
    push_cast at this
    nlinarith
  nlinarith

end growth_composition_bounds

open bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle.filtered_polynomial_evaluation growth_composition_bounds in
theorem lift_transfer_property_pls_height_bound_system_3 : lift_transfer_property_pls_height_bound_system_2 := by
  intro euler G G' hG quot nonempty_extension_existence_valuation_ideal_multiplicative_properties double_variable_polynomial_map S lead n d hl hn hρ F _ _ hd x v hyp hnx
  classical
  have h_card_bound_4 : card (S.independent_pair_structure lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ injective_option_elim_map).trans hn
  have hsize : card (S.independent_pair_structure lead ⊕ S.ν) + card (index_type_for_elimination S) ≤ 4 * (n + 1) ^ 2 + d := by
    have h : card (index_type_for_elimination S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [index_type_for_elimination, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_diff_on : ∀ i, bounded_height_number_field_structure (4 * (n + 1) ^ 2 + d) (rho_polynomial_image lead i) := fun i => by
    have h0 := general_degree_bound (hρ i) hn
    have h1 := (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.multivariate_polynomial_height_axioms_hold _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (specialized_aeval lead) h0
      (degree_bound_filtered_polynomial_evaluation lead)
    exact poly_degree_monotone_algebraic_independence_bounding h1 (by nlinarith)
  have hentry : ∀ k, bounded_height_number_field_structure (4 * (n + 1) ^ 2 + d) (rational_function_polynomial lead x k) ∧
      bounded_height_number_field_structure (4 * (n + 1) ^ 2 + d) (denominator_poly_filtered_polynomial_evaluation lead x k) := fun k => by
    have hc : bounded_height_number_field_structure 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.independent_pair_structure lead ⊕ S.ν) ℤ) := height_constant_number_field_approximation_and_witt_vectors (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 + d := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [rational_function_polynomial, denominator_poly_filtered_polynomial_evaluation, h, ↓reduceIte]
      exact ⟨poly_degree_monotone_algebraic_independence_bounding hc (by omega), poly_degree_monotone_algebraic_independence_bounding (height_constant_number_field_approximation_and_witt_vectors (c := 1) (by norm_num)) (by omega)⟩
    · simp only [rational_function_polynomial, denominator_poly_filtered_polynomial_evaluation, h, ↓reduceIte]
      have hm := (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.multivariate_polynomial_height_axioms_hold _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (degree_bound_filtered_polynomial_evaluation lead k.2.1)
      have ha := (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.multivariate_polynomial_height_axioms_hold _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (degree_bound_filtered_polynomial_evaluation lead k.1) hm
      exact ⟨poly_degree_monotone_algebraic_independence_bounding ha (by omega), poly_degree_monotone_algebraic_independence_bounding (degree_bound_filtered_polynomial_evaluation lead k.2.1) (by omega)⟩
  have total_coeff_degree : finrank ℚ F ≤ 4 * (n + 1) ^ 2 + d := by omega
  obtain ⟨a, b, ha, hb, intertwining_structured_decomposition_partition_3⟩ := nonempty_extension_existence_valuation_ideal_multiplicative_properties S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2 + d) (S.independent_pair_structure lead) S.ν (index_type_for_elimination S) (rho_polynomial_image lead) (rational_function_polynomial lead x)
      (denominator_poly_filtered_polynomial_evaluation lead x) hsize h_diff_on hentry F total_coeff_degree (x ∘ option_elim_to_sum lead) (fun s m => v s.1 (option_elim_to_sum lead m))
      (rational_function_evaluation_filtered_polynomial_evaluation x) (derivative_quotient_term x v) (rho_polynomial_vanishing_property hyp hnx) (denominator_nonzero_and_product hnx) (derivative_sum_identity_filtered_polynomial_evaluation hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2 + d) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2 + d).trans (monotone_growth_bound hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := double_variable_polynomial_map S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (lift_composition_bound_growth_composition_bounds hG n d), fun α => (hs.2.2 α).trans (lift_composition_bound_growth_composition_bounds hG n d)⟩,
      hx⟩
  · right
    have hf := hfr (fun w => frame_to_index_map lead (a w)) (fun w => frame_to_index_map lead (b w)) ha hb
    have heq : bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant (rational_function_evaluation_filtered_polynomial_evaluation x) (derivative_quotient_term x v)) (fun I s => rational_function_evaluation_filtered_polynomial_evaluation x (I s))
        (fun w => frame_to_index_map lead (a w)) (fun w => frame_to_index_map lead (b w)) =
        bounded_height_framework.V.height_sum_diophantine_approximation_framework_2_2 (S.regulator_determinant lead x v) (S.frame_ratio lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, log_height_by_label S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ option_elim_to_sum lead) l) ≤ n * ∑ b, log_height_by_label S.β x b := by
      calc _ ≤ ∑ _l : S.independent_pair_structure lead ⊕ S.ν, ∑ b, log_height_by_label S.β x b :=
            Finset.sum_le_sum fun l _ => log_height_bound_filtered_polynomial_evaluation euler hl hyp hnx _
        _ = card (S.independent_pair_structure lead ⊕ S.ν) * ∑ b, log_height_by_label S.β x b := by simp
        _ ≤ n * ∑ b, log_height_by_label S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_card_bound_4) hT
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 + d : ℕ) : ℝ) + 1))
    have fraction_surj := fraction_inequality_bound_growth_composition_bounds (g := 4 * (n + 1) ^ 2 + d) (Nat.le_add_right _ _) hT
    have hc : ((G (4 * (n + 1) ^ 2 + d) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G' (n + d) := by
      rw [hd]
      exact_mod_cast sum_log_terms_bounded hG hn d
    simp only [bounded_height_framework.V.pls_height_bound_system.rhs]
    push_cast at hf hmono fraction_surj ⊢
    linarith

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.pls_height_bound_system
