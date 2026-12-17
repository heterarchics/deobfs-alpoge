import Proofs.height_bound_statements
import Proofs.filtered_variable_polynomial

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
open elimination_height_bounds NumberField Height MvPolynomial Module bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_system System
open bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain.filtered_polynomial_evaluation
open Fintype (card)

namespace lifted_growth_finrank

theorem elementary_log_bound (hT : properties_algebraic_number_theory_minkowski) {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n)
    (F : Type) [Field F] [NumberField F] :
    (G N : ℝ) * finrank ℚ F + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (G (4 * (n + 1) ^ 2)) F ≤
      finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (G' n) F := by
  obtain ⟨-, hmono, independent_on_Z, -, hmul⟩ := hT F
  have h_param_bound_4 : N ≤ 4 * (n + 1) ^ 2 := hN.trans (by nlinarith)
  have h1 : (G N : ℝ) ≤ auxiliary_bound_gaussian_theta_transformations (G (4 * (n + 1) ^ 2)) F :=
    (independent_on_Z _).trans (hmono _ _ (hG.1.1 h_param_bound_4))
  have h2 : ((2 : ℕ) : ℝ) * auxiliary_bound_gaussian_theta_transformations (G (4 * (n + 1) ^ 2)) F ≤ auxiliary_bound_gaussian_theta_transformations (2 * G (4 * (n + 1) ^ 2)) F :=
    hmul _ _
  have h3 : 2 * G (4 * (n + 1) ^ 2) ≤ G' n := by
    have h := (growth_function_quadratic_lower_bound hG.1 (G (4 * (n + 1) ^ 2))).1
    have h' := polynomial_power_inequality_witt_vector_valuation_filtration_3 hG n
    omega
  have h4 := hmono _ _ h3
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  push_cast at h2
  have h5 := mul_le_mul_of_nonneg_left h1 hd
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left (h2.trans h4) hd
  nlinarith

end lifted_growth_finrank

open lifted_growth_finrank in
theorem implication_chain_step_five : lifted_growth_finrank := by
  intro hT euler G G' hG quot option_eval_helper scaled_polynomial S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have h_card_bound_3 : card (S.independent_pair_structure lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ sum_map_id_inl_injective).trans hn
  have hsize : card (S.independent_pair_structure lead ⊕ S.ν) + card (extended_variable_index S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (extended_variable_index S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [extended_variable_index, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_diff_on : ∀ i, bounded_height_number_field_conditions (4 * (n + 1) ^ 2) (rho_polynomial_image lead i) := fun i => by
    have h0 := general_degree_bound (hρ i) hn
    have h1 := (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.multivariate_polynomial_height_axioms_hold _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (specialized_aeval lead) h0
      (degree_bound_filtered_polynomial_evaluation lead)
    exact poly_degree_monotone_algebraic_independence_bounding h1 (by nlinarith)
  have hentry : ∀ k, bounded_height_number_field_conditions (4 * (n + 1) ^ 2) (rational_function_polynomial lead x k) ∧
      bounded_height_number_field_conditions (4 * (n + 1) ^ 2) (denominator_poly_filtered_polynomial_evaluation lead x k) := fun k => by
    have hc : bounded_height_number_field_conditions 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.independent_pair_structure lead ⊕ S.ν) ℤ) := height_C_polynomial_l1_norm_height (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [rational_function_polynomial, denominator_poly_filtered_polynomial_evaluation, h, ↓reduceIte]
      exact ⟨poly_degree_monotone_algebraic_independence_bounding hc (by omega), poly_degree_monotone_algebraic_independence_bounding (height_C_polynomial_l1_norm_height (c := 1) (by norm_num)) (by omega)⟩
    · simp only [rational_function_polynomial, denominator_poly_filtered_polynomial_evaluation, h, ↓reduceIte]
      have hm := (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.multivariate_polynomial_height_axioms_hold _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (degree_bound_filtered_polynomial_evaluation lead k.2.1)
      have ha := (bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.multivariate_polynomial_height_axioms_hold _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (degree_bound_filtered_polynomial_evaluation lead k.1) hm
      exact ⟨poly_degree_monotone_algebraic_independence_bounding ha (by omega), poly_degree_monotone_algebraic_independence_bounding (degree_bound_filtered_polynomial_evaluation lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, intertwining_structured_decomposition_partition_3⟩ := option_eval_helper S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.independent_pair_structure lead) S.ν (extended_variable_index S) (rho_polynomial_image lead) (rational_function_polynomial lead x) (denominator_poly_filtered_polynomial_evaluation lead x)
      hsize h_diff_on hentry F (x ∘ sum_map_id_inl lead) (fun s m => v s.1 (sum_map_id_inl lead m)) (rational_function_evaluation_filtered_polynomial_evaluation x) (derivative_quotient_term x v)
      (reindexed_system_satisfies hyp hnx) (denominator_nonzero_and_product hnx) (derivative_sum_identity_filtered_polynomial_evaluation hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (growth_function_product_sum_bound hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := scaled_polynomial S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (polynomial_power_inequality_witt_vector_valuation_filtration_3 hG n), fun α => (hs.2.2 α).trans (polynomial_power_inequality_witt_vector_valuation_filtration_3 hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => frame_to_index_map lead (a w)) (fun w => frame_to_index_map lead (b w)) ha hb
    have heq : height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant (rational_function_evaluation_filtered_polynomial_evaluation x) (derivative_quotient_term x v)) (fun I s => rational_function_evaluation_filtered_polynomial_evaluation x (I s))
        (fun w => frame_to_index_map lead (a w)) (fun w => frame_to_index_map lead (b w)) =
        height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x v) (S.frame_ratio lead x) a b :=
      rfl
    rw [heq] at hf
    have valuation_subring_integral : 0 ≤ ∑ b, log_height_by_label S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ sum_map_id_inl lead) l) ≤ n * ∑ b, log_height_by_label S.β x b := by
      calc _ ≤ ∑ _l : S.independent_pair_structure lead ⊕ S.ν, ∑ b, log_height_by_label S.β x b :=
            Finset.sum_le_sum fun l _ => log_height_bound_filtered_polynomial_evaluation euler hl hyp hnx _
        _ = card (S.independent_pair_structure lead ⊕ S.ν) * ∑ b, log_height_by_label S.β x b := by simp
        _ ≤ n * ∑ b, log_height_by_label S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_card_bound_3) valuation_subring_integral
    have fraction_surj : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, log_height_by_label S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, log_height_by_label S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have h_sum_bound_4 := elementary_log_bound hT hG hn F
    simp only [System.rhs, Pi.zero_apply, zero_mul, add_zero]
    linarith
