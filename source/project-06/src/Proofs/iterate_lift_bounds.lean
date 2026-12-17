import Proofs.specialization_height_bounds
import Proofs.fast_growing_iterate_bounds
import Proofs.diophantine_core_condition
import Proofs.monomial_degree_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module
open bounded_height_framework.height_bound_monomial_system (log_house)
open Fintype (card)

private theorem iterate_bound_at_multiple {G : ℕ → ℕ} (h : bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds G) {b k : ℕ} (hk : k ≤ b) :
    G (4 * b * k) + 1 ≤ G^[6] b := by
  have h4 : 4 ≤ G^[2] b := le_trans (by norm_num) (h.thousand_le_double_iterate b)
  have hb2 : b ≤ G^[2] b := h.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 b
  have h_house_bound_2 : 4 * b ≤ G^[3] b := h.entropy_subadditive h4 hb2
  have k_at_least_three : k ≤ G^[3] b := hk.trans (h.iterate_growth_lower_bound_field_lifting_and_implicit_function 3 b)
  have hK : 4 * b * k ≤ G^[4] b := h.entropy_subadditive h_house_bound_2 k_at_least_three
  have hG : G (4 * b * k) ≤ G^[5] b := h.iterate_bound_apply_g hK
  have h1 : 1 ≤ G^[5] b := h.up (le_trans (by norm_num) (h.thousand_le_double_iterate b)) (by norm_num)
  exact h.c_plus_8_le_C hG h1

private theorem mean_log_abs_norm_zero (F : Type) [Field F] [NumberField F] : local_height_weight (0 : 𝓞 F) = 0 := by
  simp [local_height_weight, bounded_height_framework.negation_vector]

theorem lift_preserves_property_a_parametrized_height_bounds_3_3 : lift_preserves_property_a_parametrized_height_bounds_3_2 := by
  intro hS G G' hL h_nondeg_jacobian_lift ι κ _ _ n s k hn hk
  set b := card ι + card κ + n + s + k
  obtain ⟨c, h_c_def_2⟩ : ∃ c : ℕ, c = 4 * b := ⟨_, rfl⟩
  have diophantine_approximation_property_holds_integral_extension_auto : k ≤ b := by omega
  have hc : 0 < c := by omega
  have degree_le_x : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  have h_derivative_bound_2 : b ≤ c * k := by rw [h_c_def_2]; nlinarith
  have hbound : G (c * k) + 1 ≤ G' b := by
    rw [h_c_def_2]
    exact hL.le (iterate_bound_at_multiple hL.1 diophantine_approximation_property_holds_integral_extension_auto) (by norm_num)
  set Q := G (c * k)
  have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hbound
  intro F _ _ J z r u g τ γ M group_action_jet_smoothness hz hr hg hM h_main_3
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  obtain ⟨-, h_closed_bound⟩ := hS F
  have h_mul_le_succ := scale _ group_action_jet_smoothness
  have complexification_tensor_lift : 1 ≤ height_bound_threshold (G' b) F := (h_closed_bound _).1
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have j_squared_eq_neg_one : 0 < J := by linarith
  have hcR : (c : ℝ) = 4 * b := by rw [h_c_def_2]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have h_period_domain_exists : J ≤ c * J := by nlinarith
  have h_k_le_b : (k : ℝ) ≤ b := Nat.cast_le.2 diophantine_approximation_property_holds_integral_extension_auto
  have from_membership : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have h_cast_mul_eq : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  have h_height_error_eq : height_error_bound Q F ≤ c * J := by
    obtain ⟨-, h_log_height_bound_3, hmono⟩ := h_closed_bound Q
    have h_nat_degree_bound_2 := hmono (G' b) (by omega)
    rw [h_log_height_bound_3]
    nlinarith
  obtain ⟨p, hp, σ, h_mem_filter_snd, hkp, h_ideal_membership_2⟩ := h_nondeg_jacobian_lift F ι κ n s (c * k) (c * J) (by omega) (by omega) hn (by omega)
    (by omega) h_height_error_eq z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans degree_le_x, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ log_house ((r i).coeff a) := bounded_height_framework.height_bound_monomial_system.height_nonneg_height_bounds_and_polynomial_evaluation _
      have h2 : (Q : ℝ) * log_house ((r i).coeff a) ≤ J := by nlinarith
      exact h2.trans h_period_domain_exists)
    (fun j hj => by
      obtain ⟨hg1, h_diag_bound, hγ⟩ := hg j hj
      refine ⟨hg1.trans degree_le_x, fun h0 => ?_, div_nonneg h_diag_bound hcpos.le, ?_⟩
      · rw [h0, mean_log_abs_norm_zero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [h_cast_mul_eq]
          field_simp
        have e₂ : (g j : ℝ) * (local_height_weight (z (u j)) / (c * J)) = (g j * (local_height_weight (z (u j)) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [h_cast_mul_eq]
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) h_period_domain_exists j_squared_eq_neg_one.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, h_mem_filter_snd, lt_of_le_of_lt degree_le_x hkp, fun P hP =>
    h_ideal_membership_2 P (bounded_height_framework.height_bound_implications.Core.null_monotone_in_parameters_core_diophantine_approximation p _ n degree_le_x hcpos _ _ γ _ s hP)⟩

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
