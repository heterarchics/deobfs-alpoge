module

public import Proofs.dist_composition_bound

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
open scoped NNReal

variable {𝔏 : Type*} [valued_complete_lattice 𝔏] {X : Type*} [MetricSpace X]

namespace bound_via_quadratic_inequality

theorem le_of_forall_delta_le {x ρ s : ℝ} (hρ : 1 ≤ ρ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 → r * x ≤ r ^ 2 * ρ ^ 2 / 2 + s) :
    x ≤ 3 / 2 * ρ * √s := by
  have h_delta_bound_3 : 0 < ρ := by linarith
  rcases hs0.lt_or_eq with hs | hs
  · obtain ⟨t, ht⟩ : ∃ t, t = √s := ⟨_, rfl⟩
    rw [← ht]
    have height_of_finite_family_nonneg : 0 < t := ht ▸ Real.sqrt_pos.mpr hs
    have height_eq_one_when_in_ring : t ≤ 1 := ht ▸ Real.sqrt_le_one.mpr hs1
    have h_norm_sq_nonneg : t ^ 2 = s := ht ▸ Real.sq_sqrt hs0
    have hr0 : 0 < t / ρ := div_pos height_of_finite_family_nonneg h_delta_bound_3
    have hr1 : t / ρ ≤ 1 := (div_le_one h_delta_bound_3).mpr (by linarith)
    have key := h (t / ρ) hr0 hr1
    have e1 : (t / ρ) ^ 2 * ρ ^ 2 = t ^ 2 := by field_simp
    have e2 : t / ρ * x = t * (x / ρ) := by ring
    have degree_formula_local_embedding_approximation : t * (x / ρ) ≤ t * (3 / 2 * t) := by
      rw [← e2]
      nlinarith [key, e1, h_norm_sq_nonneg]
    have h3 : x / ρ ≤ 3 / 2 * t := le_of_mul_le_mul_left degree_formula_local_embedding_approximation height_of_finite_family_nonneg
    rw [div_le_iff₀ h_delta_bound_3] at h3
    linarith
  · subst hs
    rw [Real.sqrt_zero, mul_zero]
    by_contra hc
    push_neg at hc
    have h_pow_bound_13 : 0 < ρ ^ 2 := by positivity
    have hr0 : 0 < min 1 (x / ρ ^ 2) := lt_min one_pos (div_pos hc h_pow_bound_13)
    have hr1 : min 1 (x / ρ ^ 2) ≤ 1 := min_le_left _ _
    have hrx : min 1 (x / ρ ^ 2) ≤ x / ρ ^ 2 := min_le_right _ _
    have key := h _ hr0 hr1
    have h_min_bound : min 1 (x / ρ ^ 2) * ρ ^ 2 ≤ x := by rwa [le_div_iff₀ h_pow_bound_13] at hrx
    nlinarith [mul_le_mul_of_nonneg_left h_min_bound hr0.le, mul_pos hr0 hc]

end bound_via_quadratic_inequality

namespace retraction_structure

variable (S : retraction_structure 𝔏 X)

theorem scaled_cross_term_inequality {n : X} (hn : n ∈ S.term_index_type) {u z : step_function_structure_entropy_decomposition_determinant 𝔏} (hu : is_zero_element u) (hz : is_zero_element z)
    {r : ℝ≥0} (hr : r ≤ 1) :
    (r : ℝ) * S.defect_term n z (S.R n u) ≤
      (r : ℝ) ^ 2 * norm_from_origin z ^ 2 / 2 + r * inner_product_form u z + S.negative_inner_sum n u z := by
  have h_squared_norm_mul : n ∈ S.Z := S.cartan_matrix_subset hn
  have witt_map_eq : S.R n u ∈ S.Z := S.mem_z n hn u hu
  have h_log_deriv_eq : is_zero_element (r • z) := scalar_mul_preserves_regular hz r
  have prime_int_p : S.R n (r • z) ∈ S.Z := S.mem_z n hn _ h_log_deriv_eq
  have h0 : is_zero_element (0 : step_function_structure_entropy_decomposition_determinant 𝔏) := step_function_structure_entropy_decomposition_determinant.F_map_mean_zero
  have hcmp := S.cmp n hn (S.R n u) witt_map_eq (r • z) h_log_deriv_eq
  rw [S.dist_eq_norm_2 n hn u hu, norm_smul_nnreal, S.b_scales_linearly _ witt_map_eq r z hz, S.b_scales_linearly _ h_squared_norm_mul r z hz] at hcmp
  have hlip := S.b_lipschitz (S.R n u) witt_map_eq (S.R n (r • z)) prime_int_p u 0 hu h0
  rw [S.prime_pl_coeff_zero _ witt_map_eq, S.prime_pl_coeff_zero _ prime_int_p, sub_zero, sub_zero] at hlip
  have h_abs_le_lower_2 : S.b u (S.R n u) - S.b u (S.R n (r • z)) ≤ norm_from_origin u * dist (S.R n u) (S.R n (r • z)) :=
    (le_abs_self _).trans hlip
  have hR := S.inner_product_bound_3 n hn u u hu hu
  rw [norm_sq_eq_sq_norm] at hR
  have hmono := S.measure_monotone_in_upper hn hu hz (s := r) (t := 1) hr
  rw [one_smul] at hmono
  have h_ih_result_2 : S.negative_inner_sum n u (r • z) = S.b u (S.R n (r • z)) - S.b u n - r * inner_product_form u z := by
    unfold negative_inner_sum defect_term
    rw [inner_smul_right_normed_cone_structure]
  rw [h_ih_result_2] at hmono
  have moller_character_formula := dist_nonneg (x := S.R n u) (y := S.R n (r • z))
  have hu0 := norm_nonneg_normed_cone_structure_3 u
  unfold defect_term
  nlinarith [sq_nonneg (norm_from_origin u - dist (S.R n u) (S.R n (r • z)))]

theorem two_scaled_bounds {n : X} (hn : n ∈ S.term_index_type) {u z : step_function_structure_entropy_decomposition_determinant 𝔏} (hu : is_zero_element u) (hz : is_zero_element z)
    {κ e ρ : ℝ} (hκ : |inner_product_form u z| ≤ κ) (he : S.defect_term n u (S.R n z) ≤ e) (hzρ : norm_from_origin z ≤ ρ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * S.defect_term n z (S.R n u) ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) ∧
      r * S.negative_inner_sum n z u ≤ r ^ 2 * ρ ^ 2 / 2 + (e + κ) := by
  have h_rprime_le_card : r.toNNReal ≤ 1 := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hr1
  have key := S.scaled_cross_term_inequality hn hu hz h_rprime_le_card
  rw [Real.coe_toNNReal _ hr0.le] at key
  have hz2 : norm_from_origin z ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 z) hzρ 2
  have norm_inv_two_real_le_one : r ^ 2 * norm_from_origin z ^ 2 ≤ r ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_left hz2 (sq_nonneg r)
  have hδ : S.negative_inner_sum n u z = S.defect_term n u (S.R n z) - inner_product_form u z := rfl
  have h_kappa_ge_one := neg_abs_le (inner_product_form u z)
  have h_nonneg_expression : 0 ≤ κ := (abs_nonneg _).trans hκ
  have hD : S.negative_inner_sum n z u = S.defect_term n z (S.R n u) - inner_product_form u z := by
    unfold negative_inner_sum
    rw [inner_symm_normed_cone_structure]
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (show 0 ≤ κ + inner_product_form u z by linarith),
      mul_nonneg hr0.le h_nonneg_expression]
  · rw [hD]
    nlinarith

theorem h_nonneg_and_bounded {n : X} (hn : n ∈ S.term_index_type) {u z : step_function_structure_entropy_decomposition_determinant 𝔏} (hu : is_zero_element u) (hz : is_zero_element z)
    {κ e : ℝ} (hκ : |inner_product_form u z| ≤ κ) (he : S.defect_term n u (S.R n z) ≤ e) :
    0 ≤ S.negative_inner_sum n u z ∧ S.negative_inner_sum n u z ≤ e + κ := by
  have h0 := S.difference_nonneg hn hu hz
  have h1 : S.negative_inner_sum n u z = S.defect_term n u (S.R n z) - inner_product_form u z := rfl
  have := neg_abs_le (inner_product_form u z)
  exact ⟨h0, by linarith⟩

theorem h_bound_by_rho_sqrt {n : X} (hn : n ∈ S.term_index_type) {u z : step_function_structure_entropy_decomposition_determinant 𝔏} (hu : is_zero_element u) (hz : is_zero_element z)
    {κ e ρ : ℝ} (hκ : |inner_product_form u z| ≤ κ) (he : S.defect_term n u (S.R n z) ≤ e) (h_div_le_3 : e + κ ≤ 1)
    (hzρ : norm_from_origin z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.negative_inner_sum n z u ≤ 3 / 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.h_nonneg_and_bounded hn hu hz hκ he
  exact bound_via_quadratic_inequality.le_of_forall_delta_le hρ (h0.trans h1) h_div_le_3 fun r hr0 hr1 =>
    (S.two_scaled_bounds hn hu hz hκ he hzρ hr0 hr1).2

theorem f_bound_by_rho_sqrt {n : X} (hn : n ∈ S.term_index_type) {u z : step_function_structure_entropy_decomposition_determinant 𝔏} (hu : is_zero_element u) (hz : is_zero_element z)
    {κ e ρ : ℝ} (hκ : |inner_product_form u z| ≤ κ) (he : S.defect_term n u (S.R n z) ≤ e) (h_div_le_3 : e + κ ≤ 1)
    (hzρ : norm_from_origin z ≤ ρ) (hρ : 1 ≤ ρ) :
    S.defect_term n z (S.R n u) ≤ 2 * ρ * √(e + κ) := by
  obtain ⟨h0, h1⟩ := S.h_nonneg_and_bounded hn hu hz hκ he
  have h := bound_via_quadratic_inequality.le_of_forall_delta_le hρ (h0.trans h1) h_div_le_3 fun r hr0 hr1 =>
    (S.two_scaled_bounds hn hu hz hκ he hzρ hr0 hr1).1
  have : 0 ≤ ρ * √(e + κ) := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  linarith

theorem dist_bound_fourth_root {n : X} (hn : n ∈ S.term_index_type) {u z : step_function_structure_entropy_decomposition_determinant 𝔏} (hu : is_zero_element u) (hz : is_zero_element z)
    (select_local_pick_structure : is_regular_point u) (hzb : is_regular_point z)
    {κ e ρ : ℝ} (hκ : |inner_product_form u z| ≤ κ) (he : S.defect_term n u (S.R n z) ≤ e) (h_div_le_3 : e + κ ≤ 1)
    (hzρ : norm_from_origin z ≤ ρ) (hρ : 1 ≤ ρ) :
    dist (S.R (S.R n z) u) (S.R (S.R n u) z) ≤ 5 * √ρ * (e + κ) ^ (1 / 4 : ℝ) := by
  obtain ⟨h_delta_nonneg_3, hδ⟩ := S.h_nonneg_and_bounded hn hu hz hκ he
  have hs0 : 0 ≤ e + κ := h_delta_nonneg_3.trans hδ
  have hA := S.dist_composition_bound hn hu hz hzb
  have hB := S.dist_composition_bound hn hz hu select_local_pick_structure
  rw [op_commutativity z u] at hB
  have hD := S.h_bound_by_rho_sqrt hn hu hz hκ he h_div_le_3 hzρ hρ
  obtain ⟨q, hq⟩ : ∃ q, q = (e + κ) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← hq]
  have zero_character_bounded_denominator : 0 ≤ q := hq ▸ Real.rpow_nonneg hs0 _
  have norm_inv_two_rat_le_one : q ^ 2 = √(e + κ) := by
    rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  have h_delta_bound_3 : 0 ≤ ρ := by linarith
  have h_lt_rho : √ρ ^ 2 = ρ := Real.sq_sqrt h_delta_bound_3
  have sqrt_nonneg_7 : 0 ≤ √ρ := Real.sqrt_nonneg ρ
  have term_vyzblb : √(e + κ) ≤ 1 := Real.sqrt_le_one.mpr h_div_le_3
  have h_sqrt_pos : 0 ≤ √(e + κ) := Real.sqrt_nonneg _
  have hss : e + κ ≤ √(e + κ) := by
    have := Real.sq_sqrt hs0
    nlinarith
  have valuation_subring_integral : 0 ≤ 2 * √ρ * q := by positivity
  have iterated_tower_bounds_2 : (2 * √ρ * q) ^ 2 = 4 * ρ * √(e + κ) := by
    rw [show (2 * √ρ * q) ^ 2 = 4 * √ρ ^ 2 * q ^ 2 by ring, h_lt_rho, norm_inv_two_rat_le_one]
  have term_zrgojx : 0 ≤ ρ * √(e + κ) := mul_nonneg h_delta_bound_3 h_sqrt_pos
  have hA' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n z) u) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg valuation_subring_integral two_ne_zero).mp ?_
    rw [iterated_tower_bounds_2]
    nlinarith
  have hB' : dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) ≤ 2 * √ρ * q := by
    refine (pow_le_pow_iff_left₀ dist_nonneg valuation_subring_integral two_ne_zero).mp ?_
    rw [iterated_tower_bounds_2]
    nlinarith
  calc dist (S.R (S.R n z) u) (S.R (S.R n u) z)
      ≤ dist (S.R (S.R n z) u) (S.R n (u ⊞₂ z)) + dist (S.R n (u ⊞₂ z)) (S.R (S.R n u) z) :=
        dist_triangle _ _ _
    _ ≤ 2 * √ρ * q + 2 * √ρ * q := add_le_add (by rw [dist_comm]; exact hA') hB'
    _ ≤ 5 * √ρ * q := by nlinarith [mul_nonneg sqrt_nonneg_7 zero_character_bounded_denominator]

end retraction_structure

end spectral_character_approximation.matroid_extension

