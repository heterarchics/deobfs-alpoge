module
public import Proofs.lagrange_coefficient_bounds
public import Proofs.bounded_model_cocycle
public import Proofs.spectrum_height_data
public import Proofs.exp_growth_valuation

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {i b : ℕ} {s : graph_data_with_weight_condition}

private theorem iterate_growth_lower_bound_linear_recurrence_and_polynomial_bounds (hG : good_function_structure_probabilistic_independence_bounds G) (h : s.model_bounded (G^[i] b)) :
    2 ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.degree_param_map_ring_hom_group * s.β.d + Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types) ≤ G^[i + 15] b := by
  have hn : s.σ.degree_param_map_ring_hom_group * s.β.d ≤ G^[i + 4] b :=
    hG.dual_scalar_mul_le (h.model.degree_param_bound hG) (hG.up h.branch.degree (by omega))
  have norm_inv_two_real_le_one : s.β.r + 2 ≤ G^[i + 2] b := hG.iterate_succ_strict_growth (hG.iterate_succ_strict_growth h.branch.values)
  have house_pow_le_pow_house : (s.β.r + 2) ^ s.β.r ≤ G^[i + 3] b := hG.two_pow_q_le_C norm_inv_two_real_le_one (hG.up h.branch.values (by omega))
  have hF : Fintype.card (extended_fiber_index s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact extended_fiber_index_card_bound hG h.model.genus_2
  have hE : s.σ.degree_param_map_ring_hom_group * s.β.d + Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types ≤ G^[i + 13] b :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (hG.up hn (by omega)) (hG.dual_scalar_mul_le hF (hG.up (h.degree_bound_bound hG) (by omega)))
  exact hG.dual_scalar_mul_le (hG.up (hG.two_pow_le_next_iterate hn) (by omega)) (hG.two_pow_q_le_C (hG.up house_pow_le_pow_house (by omega)) hE)

theorem graph_data_with_weight_condition.model_bounded.iterate_bound_by_40 (hG : good_function_structure_probabilistic_independence_bounds G) (h : s.model_bounded (G^[i] b)) :
    s.height_bound_expression_linear_recurrence_and_polynomial_bounds ≤ (G^[i + 40] b : ℕ) := by
  have hC : lagrange_coeff_norm_sum s.local_height_error_bound ≤ (G^[i + 30] b : ℕ) := by
    have := iterate_bound_growth_linear_recurrence_and_polynomial_bounds hG (h.auxiliary_card_degree_expr_bounded_by_iterate hG)
    rwa [show i + 20 + 10 = i + 30 by omega] at this
  have hM := hG.real_cast_le_iterated_growth (i := i + 30) (hG.up (iterate_growth_lower_bound_linear_recurrence_and_polynomial_bounds hG h) (by omega))
  have hR : ((s.β.r + 2 : ℕ) : ℝ) ≤ (G^[i + 31] b : ℕ) :=
    hG.real_cast_le_iterated_growth (hG.up (hG.iterate_succ_strict_growth (hG.iterate_succ_strict_growth h.branch.values)) (by omega))
  have heq : s.height_bound_expression_linear_recurrence_and_polynomial_bounds = lagrange_coeff_norm_sum s.local_height_error_bound * ((2 ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) * ((s.β.r + 2) ^ s.β.r) ^
      (s.σ.degree_param_map_ring_hom_group * s.β.d + Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types) : ℕ) : ℝ) + ((s.β.r + 2 : ℕ) : ℝ) := by
    rw [graph_data_with_weight_condition.height_bound_expression_linear_recurrence_and_polynomial_bounds]; push_cast; ring
  rw [heq]
  exact hG.iterate_bound_monotone_fast_growing_iterate_bounds_2 (hG.iterate_bound_sum (hG.iterate_bound_product hC hM (Nat.cast_nonneg _)) hR) (by omega)

private theorem iterate_growth_bound_17 (hG : good_function_structure_probabilistic_independence_bounds G) (h : s.model_bounded (G^[i] b)) :
    (s.σ.degree_param_map_ring_hom_group * s.β.d) ^ 2 * 2 ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) * ((s.σ.degree_param_map_ring_hom_group * s.β.d * (4 * s.auxiliary_degree_sq_plus_r) + 1) *
      (2 * (fiber_dim_formula s.σ.g 4 + 1)) ^ (s.σ.degree_param_map_ring_hom_group * s.β.d - 1)) ≤ G^[i + 17] b := by
  have hn : s.σ.degree_param_map_ring_hom_group * s.β.d ≤ G^[i + 4] b :=
    hG.dual_scalar_mul_le (h.model.degree_param_bound hG) (hG.up h.branch.degree (by omega))
  have hA : (s.σ.degree_param_map_ring_hom_group * s.β.d) ^ 2 * 2 ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) ≤ G^[i + 6] b :=
    hG.dual_scalar_mul_le (hG.two_pow_q_le_C hn (hG.iterate_bound_1000 (i := i + 2) (by norm_num))) (hG.two_pow_le_next_iterate hn)
  have hP : 4 * s.auxiliary_degree_sq_plus_r ≤ G^[i + 13] b := hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 10) (by norm_num)) (h.auxiliary_degree_sq_plus_r_loose_bound hG)
  have hB : s.σ.degree_param_map_ring_hom_group * s.β.d * (4 * s.auxiliary_degree_sq_plus_r) + 1 ≤ G^[i + 15] b :=
    hG.iterate_succ_strict_growth (hG.dual_scalar_mul_le (hG.up hn (by omega)) hP)
  have hS : fiber_dim_formula s.σ.g 4 ≤ G^[i + 6] b :=
    fiber_dim_formula_iterate_upper_bound hG (i := i + 2) (hG.up h.model.genus_2 (by omega)) (hG.iterate_bound_1000 (i := i) (by norm_num))
  have hS2 : 2 * (fiber_dim_formula s.σ.g 4 + 1) ≤ G^[i + 8] b :=
    hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 5) (by norm_num)) (hG.iterate_succ_strict_growth hS)
  have det_diophantine : (2 * (fiber_dim_formula s.σ.g 4 + 1)) ^ (s.σ.degree_param_map_ring_hom_group * s.β.d - 1) ≤ G^[i + 9] b :=
    hG.two_pow_q_le_C hS2 (hG.up (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hn) (by omega))
  exact hG.dual_scalar_mul_le (hG.up hA (by omega)) (hG.dual_scalar_mul_le (hG.up hB (by omega)) (hG.up det_diophantine (by omega)))

theorem graph_data_with_weight_condition.model_bounded.exp_bound_via_iterate (hG : good_function_structure_probabilistic_independence_bounds G) (h : s.model_bounded (G^[i] b)) {c Q x : ℝ} (hc : c ≤ (G^[i] b : ℕ))
    (hQ : 0 ≤ Q) (hx : 1 ≤ x) (hQx : Q ≤ Real.exp (c * x)) :
    s.exponential_growth_bound_linear_recurrence_and_polynomial_bounds Q ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := by
  have hx0 : 0 ≤ x := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.degree_param_map_ring_hom_group * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = n ^ 2 * 2 ^ n * ((n * (4 * s.auxiliary_degree_sq_plus_r) + 1) *
      (2 * (fiber_dim_formula s.σ.g 4 + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have h_val_equiv : (K : ℝ) ≤ (G^[i + 18] b : ℕ) := hG.real_cast_le_iterated_growth (hG.up (by rw [hK, hn]; exact iterate_growth_bound_17 hG h) (by omega))
  have heq : s.exponential_growth_bound_linear_recurrence_and_polynomial_bounds Q = (K : ℝ) * Q ^ (n - 1 + 1) := by
    rw [graph_data_with_weight_condition.exponential_growth_bound_linear_recurrence_and_polynomial_bounds, ← hn, mul_pow, hK]
    push_cast
    ring
  have hm : n - 1 + 1 ≤ G^[i + 5] b := by
    have : n ≤ G^[i + 4] b := hn ▸ hG.dual_scalar_mul_le (h.model.degree_param_bound hG) (hG.up h.branch.degree (by omega))
    exact hG.iterate_succ_strict_growth (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings this)
  have hc' : max c 0 ≤ (G^[i + 17] b : ℕ) := hG.iterate_bound_monotone_fast_growing_iterate_bounds_2 (max_le hc (Nat.cast_nonneg _)) (by omega)
  have preservation : max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 18] b : ℕ) :=
    hG.iterate_bound_product hc' (hG.real_cast_le_iterated_growth (hG.up hm (by omega))) (Nat.cast_nonneg _)
  have hL : (K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ) ≤ (G^[i + 40] b : ℕ) :=
    hG.iterate_bound_monotone_fast_growing_iterate_bounds_2 (hG.iterate_bound_sum h_val_equiv preservation) (by omega)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hQ' : Q ≤ Real.exp (max c 0 * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left c 0) hx0))
  have h1 : (K : ℝ) ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp (K : ℝ)] : (K : ℝ) ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (max c 0 * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc (K : ℝ) * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (max c 0 * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp (((K : ℝ) + max c 0 * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((G^[i + 40] b : ℕ) * x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hL hx0)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
