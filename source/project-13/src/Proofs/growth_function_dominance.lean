import Proofs.witt_vector_filtration_4

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices height_bound_monomial_system
open bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open Fintype (card)

private theorem polynomial_power_inequality_witt_vector_valuation_filtration_3 {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have k_at_least_three : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have eval_rename_sum_inr_eq_aeval_map : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have bounded_rational_projection_from_linear_map : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [bounded_rational_projection_from_linear_map, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem power_bound_with_growth_functions {G G' : ℕ → ℕ} {k y : ℕ} (hE : (2 * y + 3) * G y + 1 ≤ G' y)
    (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (polynomial_power_inequality_witt_vector_valuation_filtration_3 hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans (h2.trans (Nat.pow_le_pow_right (by omega) hE))

private theorem growth_function_dominance_2 {G G' : ℕ → ℕ} {y : ℕ} (hE : (2 * y + 3) * G y + 1 ≤ G' y) :
    G y ≤ G' y := by
  nlinarith

private theorem mean_log_abs_norm_zero (F : Type) [Field F] [NumberField F] : normalized_norm (0 : 𝓞 F) = 0 := by
  simp [normalized_norm, bounded_height_framework.negation_vector]

private theorem property_transfer_via_growth (h_closed_bound : height_bound_monotonicity_number_field_height_approximation) {G G' : ℕ → ℕ}
    (hG : ∀ y, (2 * y + 3) * G y + 1 ≤ G' y) (h_nondeg_jacobian_lift : field_jacobian_criterion_main.prop_main_bound_statement G) :
    field_jacobian_criterion_main.main_persistence_hypothesis G' := by
  intro ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with h_y_def_5
  set b := y + k with b_def_2
  set c := 4 * k with h_c_def
  have hc : 0 < c := by omega
  have diophantine_approximation_property_holds_integral_extension_auto : k ≤ b := by omega
  have h_log_le_sub_one : k ≤ c * b := diophantine_approximation_property_holds_integral_extension_auto.trans (Nat.le_mul_of_pos_left b hc)
  have y_hyp : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := power_bound_with_growth_functions (hG y) hk
  set Q : ℕ := (c * b + 2) ^ G y with def_q
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M group_action_jet_smoothness hz hr hg hM h_main
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, analyticity_hyp⟩ := h_closed_bound F
  have complexification_tensor_lift : 1 ≤ height_bound_function_number_field_height_approximation (G y) F := (analyticity_hyp (G y)).1
  have hmono : height_bound_function_number_field_height_approximation (G y) F ≤ height_bound_function_number_field_height_approximation (G' y) F :=
    (analyticity_hyp (G y)).2.2 _ (growth_function_dominance_2 (hG y))
  have h_mul_le_succ := scale _ group_action_jet_smoothness
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have from_membership : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [h_c_def]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_period_domain_exists : J ≤ c * J := by nlinarith
  have h_dim_bound : (k : ℝ) ≤ b := by exact_mod_cast diophantine_approximation_property_holds_integral_extension_auto
  have k_div_r_nonneg : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have h_height_error_eq : ((c * b + 2 : ℕ) : ℝ) ^ G y * height_bound_function_number_field_height_approximation (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [def_q]; push_cast; ring
    rw [e]
    nlinarith
  have hC := h_nondeg_jacobian_lift F ι κ n s y (c * b) (c * J) le_rfl y_hyp hn (by exact_mod_cast h_height_error_eq)
  obtain ⟨p, hp, σ, h_mem_filter_snd, hkp, h_ideal_membership_2⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans h_log_le_sub_one, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ log_house ((r i).coeff a) := bounded_height_framework.height_bound_monomial_system.nonneg_height_bound_monomial_system_2 _
      have h2 : (Q : ℝ) * log_house ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans h_period_domain_exists)
    (fun j hj => by
      obtain ⟨hg1, h_diag_bound, hγ⟩ := hg j hj
      refine ⟨hg1.trans h_log_le_sub_one, fun h0 => ?_, div_nonneg h_diag_bound hcpos.le, ?_⟩
      · rw [h0, mean_log_abs_norm_zero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (normalized_norm (z (u j)) / (c * J)) =
            (g j * (normalized_norm (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [k_div_r_nonneg]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h_dim_bound hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [k_div_r_nonneg]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) h_period_domain_exists j_squared_eq_neg_one.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_mem_filter_snd, lt_of_le_of_lt h_log_le_sub_one hkp, fun P hP =>
    h_ideal_membership_2 P (bounded_height_framework.height_bound_implications.Core.null_set_monotonicity p _ n h_log_le_sub_one hcpos _ _ γ _ s hP)⟩

private theorem specific_growth_bound (f_is_additive : good_function_property_number_field_approximation_and_witt_vectors) (y : ℕ) :
    (2 * y + 3) * step_three 0 1 y + 1 ≤ (y + 2) ^ (6 * 10 ^ 18) := by
  have h1 : step_three 0 1 y ≤ (0 + y + 2) ^ (0 + 11) ^ (2 * 9) := by
    unfold step_three
    rw [pow_one]
    exact (f_is_additive 0).2.1 9 y
  rw [zero_add, zero_add] at h1
  set E : ℕ := 11 ^ (2 * 9) with hE
  have implies_euclidean_plane : E + 2 ≤ 6 * 10 ^ 18 := by rw [hE]; norm_num
  set X : ℕ := (y + 2) ^ E with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hsq : (y + 2) ^ (E + 2) = (y + 2) ^ 2 * X := by rw [pow_add, mul_comm]
  calc (2 * y + 3) * step_three 0 1 y + 1 ≤ (2 * y + 3) * X + 1 := by gcongr
    _ ≤ (y + 2) ^ 2 * X := by nlinarith [Nat.zero_le (y * y * X)]
    _ = (y + 2) ^ (E + 2) := hsq.symm
    _ ≤ (y + 2) ^ (6 * 10 ^ 18) := Nat.pow_le_pow_right (by omega)  implies_euclidean_plane

theorem implication_growth_bound_instance : implication_growth_bound := fun h_closed_bound growth_hierarchy_axioms_hold h_nondeg_jacobian_lift =>
  property_transfer_via_growth h_closed_bound (specific_growth_bound growth_hierarchy_axioms_hold) h_nondeg_jacobian_lift

end bounded_height_framework.witt_vector_valuation_filtration
