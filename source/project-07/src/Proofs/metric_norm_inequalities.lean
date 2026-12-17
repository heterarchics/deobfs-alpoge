import Proofs.diophantine_approximation_estimates

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension (pair_index_to_nat)

namespace metric_norm_inequalities

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]

theorem norm_triangle_inequality_metric_norm_inequalities (x y : X) : norm_from_origin x ≤ norm_from_origin y + dist x y := by
  unfold norm_from_origin
  linarith [dist_triangle x y 0]

variable [katet_metric_space X]

theorem geodesic_squared_distance_bound (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * inner_product_form h q + W ^ 2 * norm_from_origin q ^ 2 + 2 * W * inner_product_form q V := by
  have h₁ := inner_add_le_right h (W • q) V
  rw [bregman_smul_right] at h₁
  have h₂ := norm_add_sq_x (W • q) V
  rw [norm_smul_normed_cone_structure, bregman_smul_left, mul_pow] at h₂
  rw [dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, h₂]
  linarith

theorem norm_subadditive_sieve_projection_bounds (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : norm_from_origin x = ν) (hy : norm_from_origin y = ν) : norm_from_origin (x ⊞₂ y) ≤ 2 * ν := by
  have h₁ := norm_add_sq_x x y
  have h₂ := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_2 x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [norm_nonneg_normed_cone_structure_2 (x ⊞₂ y)]

end Cone

theorem sq_le_sq_imp_le_metric_norm_inequalities {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem sequence_selector_def {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K) (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧ 44 * K ≤ L * u := by
  have height_eq_one_when_in_ring : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ height_eq_one_when_in_ring (show 1 ≤ 7 by norm_num)
  have eval_sum_result : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ height_eq_one_when_in_ring (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have pade_approx_main : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have apply_bound_lemma : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have l_pos : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, pade_approx_main, pade_approx_main.trans (mul_le_mul_of_nonneg_left hu3 l_pos)⟩

theorem quadratic_form_upper_bound_metric_norm_inequalities {u L K ν D μ S h_metric_norm_param polynomial_system_condition lie_subalgebra_construction : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (h_lower_bound_4 : L * u / 2 ≤ ν) (h_nu_upper : ν ≤ L) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ h_metric_norm_param) (hq : h_metric_norm_param - polynomial_system_condition ≤ lie_subalgebra_construction * (3 * u)) (aux_result : lie_subalgebra_construction ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ polynomial_system_condition := by
  set M := L * u with matrix_def_proof
  set δ := D / (ν - 1) with hδ
  have h_nu_bound_2 : 2 ≤ ν := by nlinarith
  have nu_delta_eq : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have h_delta_nonneg : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have h_m_sq_delta_le : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have hb_cast_k : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ h_metric_norm_param := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have eval_rename_sum_inr_eq_aeval_map : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left hb_cast_k (by linarith)
  have bounded_rational_projection_from_linear_map : lie_subalgebra_construction * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right aux_result (by linarith)
  have bounded_height_and_index_main_implication : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L := mul_le_mul_of_nonneg_left h_nu_upper (by positivity)
  have nonzero_weight_existence_main_implication_chains_2 : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left h_nu_upper (by positivity)
  have h_weight_2 : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have opaque_ten_hypothesis_implication_chain : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [matrix_def_proof]; ring
  have bilinear_vanishing_main_implication : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, matrix_def_proof]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← nu_delta_eq, hB]; ring
  nlinarith

theorem cauchy_schwarz_weighted_bound {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4)) 
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have h_unique : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have h_w_nonneg : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine sq_le_sq_imp_le_metric_norm_inequalities (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left h_unique (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine sq_le_sq_imp_le_metric_norm_inequalities (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem loc_scale {p n j : ℕ} {t η l : ℝ} (hR : parameter_constraints_main_result_estimates p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (exists_dyadic_partition t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (exists_dyadic_partition t : ℝ) ∧
    44 * (exists_dyadic_partition t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (exists_dyadic_partition t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ scaled_root_parameter η l j ∧ scaled_root_parameter η l j ≤ lo η l ∧ 0 ≤ gap_product η l ∧
    gap_product η l ≤ lo η l ^ 2 * eval_option_pl_u η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ gap_product η l ≤ 2 * (lo η l * t⁻¹) ^ 2 ∧
    eval_option_pl_u η ≤ t⁻¹ ^ 2 ∧ exists_dyadic_partition t + 2 ≤ p := by
  have shift_join : symmetry_extension.parameter_conditions η l := symmetry_extension.shift_join hR.par.eta_pos hR.par.eta_lt_quarter (by linarith [hR.par.q_times_H1_times_exp_le_H1_pi])
  have h_t_pos : (0 : ℝ) < t := by linarith [hR.sigma_tendsto_at_top]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ h_t_pos.ne'
  have h_t_pow_le_ceil : t ^ 7 ≤ (exists_dyadic_partition t : ℝ) := Nat.le_ceil _
  have h_dyadic_bound : (exists_dyadic_partition t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_lower_endpoint_bound : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) shift_join.lower_endpoint_bound
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := sequence_selector_def hR.sigma_tendsto_at_top htu h_t_pow_le_ceil h_dyadic_bound h_lower_endpoint_bound
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.sigma_tendsto_at_top]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ eval_option_pl_u η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ eval_option_pl_u η := shift_join.h_eta_bound_4
  have hw1 : eval_option_pl_u η ≤ t⁻¹ ^ 2 := by
    calc eval_option_pl_u η ≤ η := shift_join.le_eta
      _ = t⁻¹ ^ 2 := hR.width
  have l_pos : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have h_inv_bound_3 : t⁻¹ / 2 ≤ √((2 * j + 1) * eval_option_pl_u η) := Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have h_sqrt_le_one : √((2 * j + 1) * eval_option_pl_u η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have j_plus_one_le_t : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul j_plus_one_le_t hw1 (by linarith) (by linarith)
    nlinarith
  have h_lower_bound_4 : lo η l * t⁻¹ / 2 ≤ scaled_root_parameter η l j := by
    have := mul_le_mul_of_nonneg_left h_inv_bound_3 l_pos
    rw [scaled_root_parameter]
    linarith
  have h_nu_upper : scaled_root_parameter η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left h_sqrt_le_one l_pos
    rw [scaled_root_parameter]
    linarith
  have hD0 : 0 ≤ gap_product η l := by
    have : 0 ≤ hi_embedding η l - lo η l := by unfold hi_embedding lo; nlinarith [hR.par.eta_pos, hR.par.q_times_H1_times_exp_le_H1_pi]
    exact mul_nonneg l_pos this
  have h_denominator_bound : gap_product η l ≤ lo η l ^ 2 * eval_option_pl_u η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left shift_join.len l_pos
    have h₂ : η * eval_option_pl_u η ≤ t⁻¹ ^ 4 := by
      have e : η * eval_option_pl_u η = t⁻¹ ^ 2 * eval_option_pl_u η := congrArg (· * eval_option_pl_u η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [gap_product]
    nlinarith
  have hD : gap_product η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * eval_option_pl_u η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have h_eta : exists_dyadic_partition t + 2 ≤ p := by
    have h_pow_le_pow_7 : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.sigma_tendsto_at_top]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (exists_dyadic_partition t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, l_pos, h_lower_bound_4, h_nu_upper, hD0, h_denominator_bound, hD, hw1, h_eta⟩

end metric_norm_inequalities

open metric_norm_inequalities in
theorem main_implication_three_instance : metric_norm_inequalities := by
  intro hT hH aux_combined h_aux_bound h_intro_23 p _ _ weight_bracket_coefficients n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, l_pos, h_lower_bound_4, h_nu_upper, hD0, h_denominator_bound, hD, hw1, h_eta⟩ := loc_scale hR hj
  have h_t_pos : (0 : ℝ) < t := by linarith [hR.sigma_tendsto_at_top]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := scaled_root_parameter η l j with hν
  have h_nu_bound_2 : 2 ≤ ν := by nlinarith
  set q := span_single S.T j E₁ E₂ with hq
  have flat_case_split := (h_aux_bound S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR h_nu_bound_2 flat_case_split
  have h_div_le_one : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := norm_triangle_inequality_metric_norm_inequalities (q σ) (γ σ)
    rw [(flat_case_split σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (exists_dyadic_partition t + 2) → S.W.M.F := fun v => per_vertex_budget v • q (pair_index_to_nat _ v) with ha
  have h_sieve_weight : ∀ v, (a v).step_mean = 0 := fun v => by
    simp only [ha]
    rw [step_function_structure_entropy_decomposition_determinant.mass_smul, (flat_case_split _).2.1, mul_zero]
  have log_height_bound_2 : ∀ v : Fin (exists_dyadic_partition t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (pair_index_to_nat _ v)) := by
    intro v
    have scaled_norm_sq_le := hγ (pair_index_to_nat _ v)
    have hqv := (flat_case_split (pair_index_to_nat _ v)).1
    simp only [ha, per_vertex_budget]
    split_ifs with boolean_component_weight
    · rw [one_smul, dist_comm]
      linarith [scaled_norm_sq_le.2.1]
    · have hh := hH (γ (pair_index_to_nat _ v)) (q (pair_index_to_nat _ v)) (3 / t) ν (by rw [dist_comm]; exact scaled_norm_sq_le.2.1) (by linarith)
        (by rw [scaled_norm_sq_le.1]; linarith)
      rw [hqv, scaled_norm_sq_le.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), h_div_le_one]
        nlinarith
      linarith
  have hsum : (2 + (exists_dyadic_partition t : ℝ) / 2) * ν - ((exists_dyadic_partition t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (pair_index_to_nat _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => log_height_bound_2 v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := aux_combined a (ν / 2) σ h_eta fun v boolean_component_weight => by
    simp only [ha, per_vertex_budget, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [norm_smul_normed_cone_structure, (flat_case_split _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, per_vertex_budget, pair_index_to_nat]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with h_eval_3
  obtain ⟨prime_lift, h_derivative⟩ := h_intro_23 S σ hR.par hF hj hE
  have h_support_subset_3 : norm_from_origin V ≤ 2 * ν := norm_subadditive_sieve_projection_bounds _ _ (by linarith) (flat_case_split 0).1 (flat_case_split (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = morphism_evaluation_at_points p (pair_index_to_nat (exists_dyadic_partition t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have aux_result : norm_from_origin h ≤ (2 + (exists_dyadic_partition t : ℝ) / 2) * ν := by
    have := norm_triangle_inequality_metric_norm_inequalities h V
    linarith
  have hIq : inner_product_form h (γ σ) - inner_product_form h (q σ) ≤ norm_from_origin h * (3 * t⁻¹) :=
    (bregman_one_sided_lipschitz h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (h_div_le_one ▸ (hγ σ).2.1) (norm_nonneg_normed_cone_structure_2 h))
  have h_subsolution := (hγ σ).2.2 a h_sieve_weight
  rw [← hh] at h_subsolution
  have hip := quadratic_form_upper_bound_metric_norm_inequalities hu0 hu1 hK hM3 hM h_lower_bound_4 h_nu_upper hD0 hD hμ hsum h_subsolution hIq aux_result
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (exists_dyadic_partition t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (exists_dyadic_partition t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have h_kernel_bound_3 : card_sum_le_nq_pow_100 t = W + 2 := by rw [hW, card_sum_le_nq_pow_100, add_comm]
  have hA := geodesic_squared_distance_bound h (q σ) V W
  rw [(flat_case_split σ).1, prime_lift, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((exists_dyadic_partition t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (exists_dyadic_partition t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((exists_dyadic_partition t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left h_denominator_bound (show 0 ≤ (exists_dyadic_partition t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [h_derivative]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have valuation_subring_integral_2 : (0 : ℝ) < card_sum_le_nq_pow_100 t := by rw [h_kernel_bound_3]; push_cast; positivity
  have h_continuous_2 : ((card_sum_le_nq_pow_100 t : ℝ≥0) : ℝ) = 2 + (exists_dyadic_partition t : ℝ) / 2 := by rw [h_kernel_bound_3]; push_cast; rw [hWr]; ring
  have hdist : dist h (card_sum_le_nq_pow_100 t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [h_kernel_bound_3, ← midpoint_smul_add]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using shift_isometry (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((card_sum_le_nq_pow_100 t)⁻¹ • h) (q σ) = ((card_sum_le_nq_pow_100 t)⁻¹ : ℝ≥0) * dist h (card_sum_le_nq_pow_100 t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 valuation_subring_integral_2).ne' (q σ)]
        rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure]
    _ ≤ ((card_sum_le_nq_pow_100 t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (inverse_fifth_root t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, h_continuous_2, inverse_fifth_root]
        exact cauchy_schwarz_weighted_bound h_t_pos rfl hKu (by positivity) l_pos hA' hB

end bounded_height_framework.E.main_result_estimates
