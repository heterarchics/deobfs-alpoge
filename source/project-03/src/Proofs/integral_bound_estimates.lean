module
public import Proofs.elliptic_curve_approximation
public import Proofs.height_function_inequalities
public import Proofs.integral_point_height_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_3.matrix_filtration_data valuation_height_bounds_3.heights_valuations_kahler

private theorem integral_bound_w_le_h_over_k_plus_m {W H M K : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (h : W - 1 ≤ (405 * H + 400 * W + 450) / (10 ^ 4 * K + 1) + M) : W ≤ H / K + 2 * M + 10 := by
  have hK0 : 0 < K := by linarith
  have hD : 0 < 10 ^ 4 * K + 1 := by positivity
  rw [div_add' _ _ _ hD.ne', le_div_iff₀ hD] at h
  set U := H / K with hU
  have h_sub_map_le_sub : H = U * K := by rw [hU, div_mul_cancel₀ _ hK0.ne']
  have h_bound_42 : 0 ≤ U := div_nonneg hH hK0.le
  rw [h_sub_map_le_sub] at h
  have hpos : 0 < 10 ^ 4 * K - 399 := by linarith
  refine le_of_mul_le_mul_right ?_ hpos
  nlinarith [mul_nonneg h_bound_42 (sub_nonneg.2 hK), mul_nonneg hM (sub_nonneg.2 hK)]

theorem opaque_theorem_11 : main_conjunction_integral_point_heights := by
  intro hloc _ sl2_lower_nonzero N Q err last_component_2 k F _ _ a b c T hQ hc hΔ hT hcard
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = 10 ^ 4 * (k + 1) := ⟨_, rfl⟩
  rw [← hg] at hQ hcard
  set T' : Set ((Unit ⊕ Fin 4 → F) × (Unit → Unit ⊕ Fin 4 → F)) :=
    (fun p : F × F => (integral_x_coords a p.1 p.2, integral_denominators a p.1 p.2)) ''
      {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 3 * p.1 ^ 2 + a ≠ 0 ∧ p.1 + 1 ≠ 0 ∧ p.2 + 1 ≠ 0} with hT'
  have h_dual_result : ∀ q ∈ T', pair_relation_alg_closed integral_polynomials (integral_discriminant_tuple a b c) q.1 q.2 := by
    rintro _ ⟨p, ⟨hpT, -, hy, -⟩, rfl⟩
    exact elliptic_curve_height_bound_integral_point_heights c (hT p hpT).1 hy
  have h_second_component_11 : hom_dense_approximation (N g) T' := by
    intro H hH total_coeff_degree
    obtain ⟨P, hP0, hPdeg, eval_product_eq⟩ := univariate_approximation_of_mvarbitrary H hH
    have hle : ((2 * P.natDegree + 20 : ℕ) : ℕ∞) ≤ ((2 * N g + 20 : ℕ) : ℕ∞) := by
      exact_mod_cast (by omega : 2 * P.natDegree + 20 ≤ 2 * N g + 20)
    obtain ⟨p, hpT, hPp, hx, hy, hdy, hx1, hy1⟩ :=
      exists_good_point_on_elliptic_curve hP0 (fun p hp => (hT p hp).1) (hle.trans_lt hcard)
    refine ⟨_, ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩, ?_⟩
    have hcomp : integral_x_coords a p.1 p.2 ∘ Sum.inl = fun _ => p.1 := rfl
    rw [hcomp, ← eval_product_eq]
    exact hPp
  have h_card_sum : Fintype.card (Fin 5 ⊕ Unit ⊕ Fin 4) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, hg]
    omega
  obtain ⟨q, bound_inequality, h_j_bound_2⟩ := last_component_2 g (Fin 5) Unit (Fin 4) integral_polynomials h_card_sum
    (specific_values_satisfy_predicate (by omega)) F hQ (integral_discriminant_tuple a b c) T' h_dual_result h_second_component_11
  obtain ⟨p, ⟨hpT, hx, hy, hdy, hx1, hy1⟩, rfl⟩ := bound_inequality
  refine ⟨p, hpT, ?_⟩
  have h_separation_3 := (hT p hpT).1
  have linear_map_diff := integral_point_height_bound hloc hc hΔ h_separation_3 hx hy hdy hx1 hy1
    (fun w reduction_coordinate_height_dichotomy h_aeval_eq_submodule ha hb hD => (hT p hpT).2 w reduction_coordinate_height_dichotomy h_aeval_eq_submodule ha hb hD) h_j_bound_2
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.mpr Module.finrank_pos
  have moller_character_formula : (0 : ℝ) < finrank ℚ F := by linarith
  have hl : ∀ z : F, logHeight₁ z = finrank ℚ F * ht z := fun z => by
    rw [ht, mul_div_cancel₀ _ moller_character_formula.ne']
  have hnn : ∀ z : F, 0 ≤ ht z := fun z => div_nonneg (zero_le_logHeight₁ z) moller_character_formula.le
  have hsum := height_sum_polynomial_bound a b c p.1 p.2
  have hxy := (sl2_lower_nonzero F a b p.1 p.2 h_separation_3 hΔ).1
  simp only [hl, ← Finset.mul_sum] at linear_map_diff
  set S := ∑ j, ht (integral_discriminant_tuple a b c j) + ∑ l, ht (integral_x_coords a p.1 p.2 l) with hS
  set e := err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) with he
  set M := max 0 e with hM
  have omega1_relation : 0 ≤ M := le_max_left _ _
  have hed : e / finrank ℚ F ≤ M := (div_le_div_of_nonneg_right (le_max_right 0 e) moller_character_formula.le).trans
    (div_le_self omega1_relation moller_column_decomposition)
  have hE : (1 / ((g : ℝ) + 1) * (finrank ℚ F * ∑ j, ht (integral_discriminant_tuple a b c j) +
      finrank ℚ F * ∑ l, ht (integral_x_coords a p.1 p.2 l)) + e) / finrank ℚ F = S / ((g : ℝ) + 1) + e / finrank ℚ F := by
    rw [hS]
    field_simp
  rw [hE] at linear_map_diff
  have h_le_add : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by
    rw [hg]
    push_cast
    ring
  have h_s_le_bound : S ≤ 405 * (ht a + ht b + ht c) + 400 * normalized_log_height_integral_point_heights a b p.1 + 450 := by
    nlinarith [hnn a, hnn b, hnn c, hnn p.1, hnn p.2]
  have pow_g_plus_one_pos : 0 < (g : ℝ) + 1 := by positivity
  have log_bound : normalized_log_height_integral_point_heights a b p.1 - 1 ≤
      (405 * (ht a + ht b + ht c) + 400 * normalized_log_height_integral_point_heights a b p.1 + 450) / (10 ^ 4 * ((k : ℝ) + 1) + 1) + M := by
    rw [← h_le_add]
    calc normalized_log_height_integral_point_heights a b p.1 - 1 ≤ S / ((g : ℝ) + 1) + e / finrank ℚ F := linear_map_diff
      _ ≤ _ := add_le_add (div_le_div_of_nonneg_right h_s_le_bound pow_g_plus_one_pos.le) hed
  have hfin := integral_bound_w_le_h_over_k_plus_m (add_nonneg (add_nonneg (hnn a) (hnn b)) (hnn c)) omega1_relation
    (by have := k.cast_nonneg (α := ℝ); linarith) log_bound
  rwa [hM, he, hg] at hfin

end valuation_height_bounds_3.Integral
