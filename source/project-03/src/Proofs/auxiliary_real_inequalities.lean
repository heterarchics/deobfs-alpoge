module
public import Proofs.log_height_bound_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound
open bounded_height_framework.V.algebraic_independence_bounding

private theorem power_inequalities_for_nonneg {s : ℝ} (hs : 0 ≤ s) : s + 1 ≤ (s + 1) ^ 2 ∧ 1 ≤ (s + 1) ^ 3 ∧ s + 1 ≤ (s + 1) ^ 3 ∧
    s ^ 2 ≤ (s + 1) ^ 3 ∧ s ^ 3 ≤ (s + 1) ^ 3 := by
  have h1 : 1 ≤ s + 1 := by linarith
  have h2 : s ^ 2 ≤ (s + 1) ^ 2 := pow_le_pow_left₀ hs (by linarith) 2
  have h3 : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  exact ⟨le_self_pow₀ h1 (by norm_num), one_le_pow₀ h1, le_self_pow₀ h1 (by norm_num), h2.trans h3,
    pow_le_pow_left₀ hs (by linarith) 3⟩

private theorem product_inequalities_chain {g k s : ℝ} (hk : 0 ≤ k) (h_k_le_g : k ≤ g) (hgs : g ≤ s) :
    g * k ≤ (s + 1) ^ 2 ∧ g * s ≤ (s + 1) ^ 2 ∧ g ≤ (s + 1) ^ 2 ∧ g * (1 + g - k) ≤ (g + 1) ^ 2 ∧
      g ≤ (g + 1) ^ 2 ∧ g + 2 ≤ 2 * (g + 1) ^ 2 ∧ g * s ^ 2 ≤ s ^ 3 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1600000 in
public theorem auxiliary_real_inequality_theorem : auxiliary_real_inequality_main_log_height_bound := by
  intro s extend_scalars_submodule_theta_series_lie_algebra g n k k₁ m c e d' X schmidt_subspace_conditions h_witness_59 hπ hG hD hW h_k_le_g hgs hns hsK hc he hd hX h_analytic_5 h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy
  have k_le_g : (k : ℝ) ≤ g := by exact_mod_cast h_k_le_g
  have hgs' : (g : ℝ) ≤ s := by exact_mod_cast hgs
  have h_n_le_s : (n : ℝ) ≤ s := by exact_mod_cast hns
  have scalar_bound : 8 * ((s : ℝ) + 1) ^ 3 ≤ extend_scalars_submodule_theta_series_lie_algebra := by exact_mod_cast hsK
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set ε : ℝ := 1 / (aux_bound_g_n g n + 1 : ℝ) with hε
  set u : ℝ := 1 / (n + 1 : ℝ) with hu
  have hε0 : 0 < ε := by positivity
  have hu0 : 0 < u := by positivity
  set δ : ℝ := 1 / (extend_scalars_submodule_theta_series_lie_algebra + 1 : ℝ) with hδ
  have h_delta_nonneg_2 : 0 < δ := by positivity
  obtain ⟨hgk, h_chain_bound, hg2, hgg, hgg', h_product_ineq, poly_struct_invariance⟩ := product_inequalities_chain transition_matrix_existence k_le_g hgs'
  obtain ⟨hsq, p_adic_quotient_comp, h_bound_le_threshold, product_le_exponential, card_le_two_pow_threshold⟩ := power_inequalities_for_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have h_eps_def : ε * (100 * (g + 1) ^ 2 * (n + 1) + 1) = 1 := by
    rw [hε]; unfold aux_bound_g_n; push_cast; field_simp
  have h_triple_bound_2 : δ * (extend_scalars_submodule_theta_series_lie_algebra + 1) = 1 := by rw [hδ]; field_simp
  have hum : u * (n + 1) = 1 := by rw [hu]; field_simp
  have h2' : hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + h_witness_59) * δ + c := by
    rw [hδ, mul_one_div]; exact h2
  have h_g3_fixed : hG ≤ ((m + 1 + δ) * X + schmidt_subspace_conditions + c) * e := (div_le_iff₀ (by linarith)).1 h3
  have inv_g_le_eps : ε * (g + 1) ^ 2 * (n + 1) ≤ 1 / 100 := by
    have e2 : ε * (100 * (g + 1) ^ 2 * (n + 1) + 1) = 100 * (ε * (g + 1) ^ 2 * (n + 1)) + ε := by ring
    linarith
  have eps_g_sq_bound : ε * (g + 1) ^ 2 ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_right inv_g_le_eps hu0.le
    have e1 : ε * (g + 1) ^ 2 * (n + 1) * u = ε * (g + 1) ^ 2 := by
      rw [mul_assoc, mul_comm (n + 1 : ℝ) u, hum, mul_one]
    linarith
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by positivity)]; linarith
  have delta_poly_bound : δ * (8 * ((s : ℝ) + 1) ^ 3) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left scalar_bound h_delta_nonneg_2.le
    linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hs1 : (1 : ℝ) ≤ s + 1 := by linarith
  have delta_bound_2 : δ * ((s : ℝ) + 1) ^ 2 ≤ u / 8 := by
    have a : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) ≤ 1 / 8 := by
      have b : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) ≤ δ * ((s : ℝ) + 1) ^ 2 * (s + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : δ * ((s : ℝ) + 1) ^ 2 * (s + 1) = δ * (8 * ((s : ℝ) + 1) ^ 3) / 8 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right a hu0.le
    have e1 : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) * u = δ * ((s : ℝ) + 1) ^ 2 := by
      rw [mul_assoc, mul_comm (n + 1 : ℝ) u, hum, mul_one]
    linarith
  have delta_bound_3 : δ * ((s : ℝ) + 1) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hsq h_delta_nonneg_2.le
    linarith
  have hδ1 : δ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hs1 h_delta_nonneg_2.le
    linarith
  have h_s_mul_delta_le : (s : ℝ) * δ ≤ δ * ((s : ℝ) + 1) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) h_delta_nonneg_2.le
  have hsδ : (s : ℝ) * δ ≤ 1 / 8 := by linarith
  have k_delta_le_s_delta : (k : ℝ) * δ ≤ s * δ := mul_le_mul_of_nonneg_right (k_le_g.trans hgs') h_delta_nonneg_2.le
  have h_k_delta_bound : (k : ℝ) * δ ≤ 1 / 8 := by linarith
  have epsilon_minus_one_mem : ε * (g + 2) ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left h_product_ineq hε0.le
    linarith
  have h_eps_bound : ε * (1 + g - k) ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) + g - k ≤ g + 2) hε0.le
    linarith
  have hε2 : ε ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ g + 2) hε0.le
    linarith
  have s1 : 2 * hπ ≤ e * X * (2 * k + k * δ + ε) + k * e * schmidt_subspace_conditions + k * e * c + c * d' := by
    have := mul_le_mul_of_nonneg_left h_g3_fixed transition_matrix_existence
    linarith
  have s2 : (k + 2 - ε * (1 + g - k)) * (e * X) ≤ hπ + (hπ + e * X + h_witness_59) * δ + c + (1 + g - k) * s * d' := by
    have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ g - k)
    linarith
  have main_theorem_chain_2_main_implication_chains : (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * X ≤ ((1 + δ) * k + 2 * δ * s) * schmidt_subspace_conditions + ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) := by
    have a := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have b := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy h_delta_nonneg_2.le
    have hcd : c * d' ≤ c * s := mul_le_mul_of_nonneg_left hd hc
    have h_mul_le_mul_4 : (1 + δ) * (c * d') ≤ (1 + δ) * (c * s) := mul_le_mul_of_nonneg_left hcd (by linarith)
    have theorem_aux : (1 + g - k) * s * d' ≤ (1 + g) * s * s := by
      have : (1 + g - k) * s * d' ≤ (1 + g - k) * s * s :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg (by linarith) (Nat.cast_nonneg s))
      have h2 : ((1 : ℝ) + g - k) * s * s ≤ (1 + g) * s * s := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) + g - k ≤ 1 + g) (by positivity : (0 : ℝ) ≤ s * s)
        linarith
      linarith
    have key : e * ((4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * X) ≤ e * (((1 + δ) * k + 2 * δ * s) * schmidt_subspace_conditions + ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s)) := by
      have teichmuller_lift_zero_teichmuller_lift_aggregation : 2 * δ * s * X ≤ 2 * δ * s * (e * X) := by
        have : X ≤ e * X := by have := mul_le_mul_of_nonneg_right he hX; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have scaled_product_param : 2 * δ * s * schmidt_subspace_conditions ≤ 2 * δ * s * (e * schmidt_subspace_conditions) := by
        have : schmidt_subspace_conditions ≤ e * schmidt_subspace_conditions := by have := mul_le_mul_of_nonneg_right he h_analytic_5; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have delta_s_bound : (1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s ≤
          e * ((1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) := by
        have : 0 ≤ (1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s := by positivity
        have := mul_le_mul_of_nonneg_right he this
        linarith
      linarith
    exact le_of_mul_le_mul_left key (by linarith)
  have H_product_rule : (1 + δ) * (k * δ + ε) ≤ 9 / 8 * (1 / 8 + 1 / 50) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have h_coefficient_lower : 3 ≤ (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by linarith
  have f1 : (g : ℝ) * (ε * (1 + g - k)) ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hgg hε0.le
    linarith
  have pair_five_eq_ex : (g : ℝ) * ε ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hgg' hε0.le
    linarith
  have f2 : (g : ℝ) * (k * δ) ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgk h_delta_nonneg_2.le
    linarith
  have parametric_hypotheses_imply_cardinality_bound : (g : ℝ) * δ ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hg2 h_delta_nonneg_2.le
    linarith
  have pair_four_eq_and : (g : ℝ) * (δ * s) ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_chain_bound h_delta_nonneg_2.le
    linarith
  have G_property_6 : (g : ℝ) * ((1 + δ) * (k * δ + ε)) ≤ 9 / 8 * (g * (k * δ) + g * ε) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 9 / 8)
      (by positivity : (0 : ℝ) ≤ g * (k * δ + ε))
    linarith
  have g_satisfies_property_8 : (s : ℝ) * δ ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq h_delta_nonneg_2.le
    linarith
  have g_satisfies_property_9 := mul_le_mul_of_nonneg_left h_coefficient_lower hu0.le
  have h_matrix_action : 2 * ((1 + δ) * k + 2 * δ * s) ≤ ((g : ℝ) / 2 + u) * (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by
    linarith only [k_le_g, f1, f2, parametric_hypotheses_imply_cardinality_bound, pair_four_eq_and, pair_five_eq_ex, G_property_6, g_satisfies_property_8, g_satisfies_property_9, delta_bound_2, k_delta_le_s_delta, hu0]
  have hK1 : 0 ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) := by positivity
  have hRK : 2 * ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) * (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by
    have a : ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) := by
      have index_three : (k : ℝ) * c ≤ s * c := mul_le_mul_of_nonneg_right (k_le_g.trans hgs') hc
      have exponential_size_bound : (1 + δ) * (k * c + c * s) ≤ 9 / 8 * (2 * (s * c)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      have complex_expression_le_bound : (s : ℝ) * c ≤ ((s : ℝ) + 1) ^ 3 * c := mul_le_mul_of_nonneg_right (by linarith [h_bound_le_threshold]) hc
      have bound_le_two_pow_threshold : c ≤ ((s : ℝ) + 1) ^ 3 * c := by
        have := mul_le_mul_of_nonneg_right p_adic_quotient_comp hc; linarith
      have implies_nine_le : δ * s ≤ 1 / 8 := by linarith
      linarith only [index_three, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, implies_nine_le, hc]
    have := mul_le_mul_of_nonneg_left h_coefficient_lower hK1
    linarith only [a, this, hK1]
  have hP0 : 0 < (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by linarith
  have fin : (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * (2 * X) ≤ (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * (((g : ℝ) / 2 + u) * schmidt_subspace_conditions + (10 * ((s : ℝ) + 1) ^ 3 * (c + 1))) := by
    have := mul_le_mul_of_nonneg_right h_matrix_action h_analytic_5
    linarith only [main_theorem_chain_2_main_implication_chains, this, hRK]
  exact le_of_mul_le_mul_left fin hP0

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.main_log_height_bound
