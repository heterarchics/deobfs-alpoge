module
public import Proofs.field_sieve_approximation_2
public import Proofs.rational_approx_height
public import Proofs.rational_approximation_sum
public import Proofs.weighted_prime_exception
public import Proofs.reduction_map_commutes

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem eval_smul_linear_field_galois_approximation (w : main_construction_data_additive_combinatorics_sieve L) (P : Nat.Primes) (c : ℝ≥0) (y : w.W.M.F) :
    w.truncated_composition_in_kernel P (c • y) = c • w.truncated_composition_in_kernel P y := by
  unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
  split_ifs with hP
  · exact reduction_data_field_valuation_galois.proj_smul_x _ c y
  · simp

private theorem power_inequalities_from_S9 {S G : ℝ} (hS : 100 ≤ S) (hG : S ^ 9 ≤ G) :
    1 ≤ G ∧ 1000 * S ^ 3 ≤ G ^ 2 ∧ 2 * S ^ 3 ≤ G ^ 2 ∧ 3 * G + 4 * 10 ^ 5 * S ^ 5 ≤ G ^ 2 := by
  have hS1 : 1 ≤ S := by linarith
  have mul_le_mul_bound_2 : S ^ 5 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have q_pow_scaled_lambda : S ^ 3 ≤ S ^ 9 := pow_le_pow_right₀ hS1 (by norm_num)
  have reduction_coordinate_height_dichotomy : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢
    linarith
  have wronskian_valuation_bounds : 1 ≤ G := by linarith
  have h_iso : 10 ^ 6 * G ≤ G ^ 2 := by nlinarith
  refine ⟨wronskian_valuation_bounds, by linarith, by linarith, by linarith⟩

private theorem log_and_linear_bounds {S c : ℝ} (hS : 100 ≤ S) (hc0 : 0 ≤ c) :
    0 ≤ 20 * S * (1 + Real.log (S / S⁻¹ ^ 10)) ∧ S * (20 * S * (1 + Real.log (S / S⁻¹ ^ 10))) ≤ 240 * S ^ 3 ∧
      0 ≤ c * (S + 1) ∧ S * (c * (S + 1)) ≤ 2 * c * S ^ 2 := by
  have hS0 : 0 < S := by linarith
  have he : S / S⁻¹ ^ 10 = S ^ 11 := by field_simp
  have hl : Real.log (S / S⁻¹ ^ 10) = 11 * Real.log S := by rw [he, Real.log_pow]; norm_num
  have h_last_bound_4 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have l_ne_one : Real.log S ≤ S := by linarith [Real.log_le_sub_one_of_pos hS0]
  rw [hl]
  have main_implication_13 : S ≤ S ^ 2 := by nlinarith
  refine ⟨by positivity, ?_, by positivity, by nlinarith [mul_le_mul_of_nonneg_left main_implication_13 hc0]⟩
  have : 1 + 11 * Real.log S ≤ 12 * S := by linarith
  have h_pow_le_pow_30 : 0 ≤ 20 * S * S := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h_pow_le_pow_30]

private theorem rat_smul_preservation (w : main_construction_data_additive_combinatorics_sieve L) {a : w.W.M.F} {R germ_at_zero_2 S δ : ℝ} (ha : w.IsRat a R germ_at_zero_2) (hR : 0 ≤ R)
    (h_m_bound : 0 ≤ germ_at_zero_2) {v : ∀ P : Nat.Primes, (w.A.res P).M.F} (boolean_component_weight : ∀ P ∈ w.multiplicative_submultiplicative, dist (w.truncated_composition_in_kernel P a) (v P) ≤ δ)
    {c : ℝ≥0} (hc : (c : ℝ) ≤ S) :
    w.IsRat (c • a) (S * R) (S * germ_at_zero_2) ∧ ∀ P ∈ w.multiplicative_submultiplicative, dist (w.truncated_composition_in_kernel P (c • a)) (c • v P) ≤ S * δ := by
  refine ⟨(ha.smul c).mono (mul_le_mul_of_nonneg_right hc hR) (mul_le_mul_of_nonneg_right hc h_m_bound),
    fun P hP => ?_⟩
  rw [eval_smul_linear_field_galois_approximation, normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul hc (boolean_component_weight P hP) dist_nonneg ((NNReal.coe_nonneg c).trans hc)

private theorem add_step_in_D (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {Q δ : ℝ} (hQ : 100 ≤ Q) (mat_vec_eq_delta : w.supported_by_K_only ≤ Q)
    (hδ : 1 / Q ≤ δ) (hδ₁ : δ ≤ 1) (hΛ : Q ^ 10 ≤ ω.Λ) {c b : w.W.M.F} {right_divisibility obtain_divisibility transfer_data_structure_weight_decomposition_proximity q_expansion_image_ball : ℝ} (h_transform_set_2 : right_divisibility ≤ Q)
    (hRb : obtain_divisibility ≤ Q) (hBc : transfer_data_structure_weight_decomposition_proximity ≤ Q) (h_extra_bound_2 : q_expansion_image_ball ≤ Q) (hc : w.IsRat c right_divisibility transfer_data_structure_weight_decomposition_proximity) (hb : w.IsRat b obtain_divisibility q_expansion_image_ball)
    {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.weight_exception_sum_bound ε fun P => dist (w.truncated_composition_in_kernel P c) (t P) ≤ e) (hbu : ∀ P ∈ w.multiplicative_submultiplicative, dist (w.truncated_composition_in_kernel P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' (right_divisibility + obtain_divisibility + δ) (transfer_data_structure_weight_decomposition_proximity + q_expansion_image_ball + 10 * w.supported_by_K_only * (right_divisibility + obtain_divisibility + 1) * Real.log Q) ∧
      ω.weight_exception_sum_bound (ε + δ) fun P => dist (w.truncated_composition_in_kernel P c') (t P ⊞₂ u P) ≤ e + e' + δ := by
  obtain ⟨c', hc', -, hm⟩ := rational_approximation_sum_existence w ω hω hQ mat_vec_eq_delta hδ hδ₁ h_transform_set_2 hRb hBc h_extra_bound_2 hΛ hc hb
  refine ⟨c', hc', prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω hct hm) le_rfl fun P hP h => ?_⟩
  obtain ⟨h1, h2, -⟩ := h
  have h3 := shift_preserves_distance_orthogonal_shift_algebra (w.truncated_composition_in_kernel P c) (w.truncated_composition_in_kernel P b) (t P) (u P)
  have h4 := dist_triangle (w.truncated_composition_in_kernel P c') (w.truncated_composition_in_kernel P c ⊞₂ w.truncated_composition_in_kernel P b) (t P ⊞₂ u P)
  linarith [hbu P (hω hP)]

private theorem h_and_kappa_bounds {S L δ B R H k c : ℝ} (hS : 100 ≤ S) (l_pos : 0 ≤ L) (hL : L ≤ 2 * S) (hδ : δ ≤ 1)
    (k_at_least_three : k ≤ 3) (hc0 : 0 ≤ c) (hR : R ≤ (1 + 250 * k) * S ^ 3) (hH : H ≤ B + k * (10 ^ 5 * c) * S ^ 4) :
    R + 240 * S ^ 3 + δ ≤ (1 + 250 * (k + 1)) * S ^ 3 ∧
      H + 2 * c * S ^ 2 + 10 * c * (R + 240 * S ^ 3 + 1) * L ≤ B + (k + 1) * (10 ^ 5 * c) * S ^ 4 := by
  have det_diophantine : 1 ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  refine ⟨by nlinarith, ?_⟩
  have hk' := mul_le_mul_of_nonneg_right k_at_least_three (by positivity : (0 : ℝ) ≤ S ^ 3)
  have hX : R + 240 * S ^ 3 + 1 ≤ 992 * S ^ 3 := by nlinarith
  have deriv_integrable : (R + 240 * S ^ 3 + 1) * L ≤ 992 * S ^ 3 * (2 * S) :=
    (mul_le_mul_of_nonneg_right hX l_pos).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have eval_sum_result : 10 * c * ((R + 240 * S ^ 3 + 1) * L) ≤ 10 * c * (992 * S ^ 3 * (2 * S)) :=
    mul_le_mul_of_nonneg_left deriv_integrable (by positivity)
  have coefficients_realizable_as_mvpolynomials : 2 * S ^ 2 + 10 * (992 * S ^ 3 * (2 * S)) ≤ 10 ^ 5 * S ^ 4 := by
    have : S ^ 3 * S = S ^ 4 := by ring
    have h_sq_le_pow4 : S ^ 2 ≤ S ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hcp := mul_le_mul_of_nonneg_left coefficients_realizable_as_mvpolynomials hc0
  have e1 : 10 * c * (R + 240 * S ^ 3 + 1) * L = 10 * c * ((R + 240 * S ^ 3 + 1) * L) := by ring
  rw [e1]
  nlinarith

private theorem rat_addition_with_G_bound (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (hω : w.monotone_predicate_le ω) {S G B k : ℝ} (hS : 100 ≤ S)
    (imag_lower_bound : w.supported_by_K_only ≤ S) (filtered_filtration : S ^ 9 ≤ G) (hB : B ≤ 3 * G) (nonvanishing_log_representation : Real.log G ≤ S) (hΛ : G ^ 1000 ≤ ω.Λ)
    (k_at_least_three : k ≤ 3) {c b : w.W.M.F}
    (hc : w.IsRat c ((1 + 250 * k) * S ^ 3) (B + k * (10 ^ 5 * w.supported_by_K_only) * S ^ 4))
    (hb : w.IsRat b (240 * S ^ 3) (2 * w.supported_by_K_only * S ^ 2)) {t u : ∀ P : Nat.Primes, (w.A.res P).M.F} {ε e e' : ℝ}
    (hct : ω.weight_exception_sum_bound ε fun P => dist (w.truncated_composition_in_kernel P c) (t P) ≤ e) (hbu : ∀ P ∈ w.multiplicative_submultiplicative, dist (w.truncated_composition_in_kernel P b) (u P) ≤ e') :
    ∃ c', w.IsRat c' ((1 + 250 * (k + 1)) * S ^ 3) (B + (k + 1) * (10 ^ 5 * w.supported_by_K_only) * S ^ 4) ∧
      ω.weight_exception_sum_bound (ε + S⁻¹ ^ 10) fun P => dist (w.truncated_composition_in_kernel P c') (t P ⊞₂ u P) ≤ e + e' + S⁻¹ ^ 10 := by
  obtain ⟨wronskian_valuation_bounds, h_power_ineq_6, power_ineq_result, h_bound_ge⟩ := power_inequalities_from_S9 hS filtered_filtration
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hc0 : 0 ≤ w.supported_by_K_only := by have := w.entropy_admissible.hundred; linarith
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have det_diophantine : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
  have hQ : 100 ≤ G ^ 2 := by linarith
  have h_s_le_s_cubed : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
  have mat_vec_eq_delta : w.supported_by_K_only ≤ G ^ 2 := by linarith
  have h_inv_sq_bound : 1 / G ^ 2 ≤ S⁻¹ ^ 10 := by
    have eval_sum_result : S ^ 10 ≤ G ^ 2 := by
      calc S ^ 10 = (S ^ 5) ^ 2 := by ring
        _ ≤ G ^ 2 := pow_le_pow_left₀ (by positivity)
          ((pow_le_pow_right₀ hS1 (by norm_num : 5 ≤ 9)).trans filtered_filtration) 2
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) eval_sum_result
  have g_pow_bound_2 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    calc (G ^ 2) ^ 10 = G ^ 20 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ wronskian_valuation_bounds (by norm_num)
      _ ≤ ω.Λ := hΛ
  have l_pos : 0 ≤ Real.log (G ^ 2) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have h_linarith_bound : (0 : ℝ) ≤ S ^ 3 := by positivity
  have alg_dep_matroid_closure : (0 : ℝ) ≤ S ^ 4 := by positivity
  have h_supported_bound : w.supported_by_K_only * S ^ 4 ≤ S ^ 5 := by
    have : S ^ 5 = S * S ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right imag_lower_bound alg_dep_matroid_closure
  have transition_matrix_existence : k * (10 ^ 5 * w.supported_by_K_only) * S ^ 4 ≤ 3 * 10 ^ 5 * S ^ 5 ∨ k * (10 ^ 5 * w.supported_by_K_only) * S ^ 4 ≤ 0 := by
    rcases le_or_gt 0 k with hk | hk
    · left
      have h1 : k * (w.supported_by_K_only * S ^ 4) ≤ 3 * S ^ 5 :=
        (mul_le_mul_of_nonneg_left h_supported_bound hk).trans (mul_le_mul_of_nonneg_right k_at_least_three (by positivity))
      nlinarith
    · right
      have : 0 ≤ 10 ^ 5 * w.supported_by_K_only * S ^ 4 := by positivity
      nlinarith
  have h_transform_set_2 : (1 + 250 * k) * S ^ 3 ≤ G ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right k_at_least_three h_linarith_bound]
  have hBc : B + k * (10 ^ 5 * w.supported_by_K_only) * S ^ 4 ≤ G ^ 2 := by
    have h5 : 0 ≤ S ^ 5 := by positivity
    rcases transition_matrix_existence with h | h <;> nlinarith
  have h_extra_bound_2 : 2 * w.supported_by_K_only * S ^ 2 ≤ G ^ 2 := by
    have : w.supported_by_K_only * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right imag_lower_bound (by positivity)
    have e : S * S ^ 2 = S ^ 3 := by ring
    linarith
  obtain ⟨c', hc', hm⟩ :=
    add_step_in_D w ω hω hQ mat_vec_eq_delta h_inv_sq_bound hδ1 g_pow_bound_2 h_transform_set_2 (by linarith) hBc h_extra_bound_2 hc hb hct hbu
  obtain ⟨h1, h2⟩ := h_and_kappa_bounds (B := B) (c := w.supported_by_K_only) hS l_pos hL hδ1 k_at_least_three hc0 le_rfl le_rfl
  refine ⟨c', hc'.mono h1 ?_, hm⟩
  linarith

private theorem combined_polynomial_inequalities {S c : ℝ} (hS : 100 ≤ S) (imag_lower_bound : c ≤ S) :
    1001 * S ^ 3 ≤ S ^ 7 ∧ 4 * (10 ^ 5 * c) * S ^ 4 ≤ S ^ 30 ∧ 4 * S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * (S * S⁻¹ ^ 10 + S⁻¹ ^ 10) ≤ S⁻¹ ^ 8 := by
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h2 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
  have h4 : (10 : ℝ) ^ 8 ≤ S ^ 4 := by
    have : S ^ 4 = S ^ 2 * S ^ 2 := by ring
    nlinarith
  have h5 : (10 : ℝ) ^ 10 ≤ S ^ 5 := by
    have : S ^ 5 = S ^ 4 * S := by ring
    nlinarith
  have h_pow_le_pow_29 : S ^ 5 ≤ S ^ 25 := pow_le_pow_right₀ hS1 (by norm_num)
  have hu0 : 0 < S⁻¹ := by positivity
  have hu : S⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have cover_by_balls : S * S⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h_succ_bound : 0 ≤ S⁻¹ ^ 8 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : S ^ 7 = S ^ 3 * S ^ 4 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 3)]
  · have h_supported_bound : c * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right imag_lower_bound (by positivity)
    have bounded_height_and_index_main_implication : S * S ^ 4 = S ^ 5 := by ring
    have : S ^ 30 = S ^ 5 * S ^ 25 := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S ^ 5)]
  · have : S⁻¹ ^ 10 = S⁻¹ ^ 9 * S⁻¹ := by ring
    nlinarith [(by positivity : (0 : ℝ) ≤ S⁻¹ ^ 9)]
  · have e1 : S * S⁻¹ ^ 10 = S⁻¹ ^ 8 * S⁻¹ := by
      calc S * S⁻¹ ^ 10 = (S * S⁻¹) * (S⁻¹ ^ 8 * S⁻¹) := by ring
        _ = S⁻¹ ^ 8 * S⁻¹ := by rw [cover_by_balls, one_mul]
    have e2 : S⁻¹ ^ 10 = S⁻¹ ^ 8 * (S⁻¹ * S⁻¹) := by ring
    rw [e1, e2]
    have : S⁻¹ * S⁻¹ ≤ S⁻¹ := by nlinarith
    nlinarith

theorem main_construction_data_additive_combinatorics_sieve.rat_construction_with_local_data (w : main_construction_data_additive_combinatorics_sieve L) {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {y₀ : w.W.M.F}
    {B : ℝ} (hy₀ : w.IsRat y₀ (S ^ 3) B) (hB : B ≤ 3 * G) {Γ Γ' : Type} {Z : saturation_set → Γ} {X' : saturation_set → Γ'}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hX' : Loc X') (h_intro_var_36 : H Z ≤ S ^ 2) (h_continuous_on_4 : H X' ≤ S ^ 2) {I I' : Finset pair_index_type_entropy_decomposition_determinant}
    (hI : H (coordinate_projection_probabilistic_independence_bounds I) ≤ S ^ 2) (hI' : H (coordinate_projection_probabilistic_independence_bounds I') ≤ S ^ 2) {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hT : (T : ℝ) ≤ S) :
    ∃ y, w.IsRat y (S ^ 7) (B + S ^ 30) ∧ ω.weight_exception_sum_bound (S⁻¹ ^ 9) fun P =>
      dist (w.truncated_composition_in_kernel P y) ((((w.truncated_composition_in_kernel P y₀ ⊞₂ θ • gamma_condition (w.A.res P) X') ⊞₂ T • gamma_condition (w.A.res P) Z) ⊞₂
        T • indexed_module_construction (w.A.res P) I) ⊞₂ θ • indexed_module_construction (w.A.res P) I') ≤ S⁻¹ ^ 8 := by
  obtain ⟨⟨hS, h_s_upper_bound, h_log_nonneg_28, hΛ⟩, hω, c1_nonneg⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_support_ge_100_2 := w.entropy_admissible.hundred
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith
  have imag_lower_bound : w.supported_by_K_only ≤ S := (le_self_pow₀ (by linarith) (by norm_num)).trans c1_nonneg
  have filtered_filtration : S ^ 9 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans h_s_upper_bound
  obtain ⟨hr0, hr, height_bound_with_discriminant_height_and_lattice_definitions, hh⟩ := log_and_linear_bounds hS hc0
  have h_delta_nonneg_3 : 0 < S⁻¹ ^ 10 := by positivity
  have hδ1 : S⁻¹ ^ 10 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  have hn : ∀ J : Finset pair_index_type_entropy_decomposition_determinant, H (coordinate_projection_probabilistic_independence_bounds J) ≤ S ^ 2 → p_adic_norm_formula (indexed_module_construction w.W J) ≤ S := fun J left_kernel_of_one_minus_eps => by
    have h := (satisfies_with_energy (W := w.W) J).2
    nlinarith [norm_nonneg_normed_cone_structure_3 (indexed_module_construction w.W J)]
  obtain ⟨a1, imaginary_part_inequality, -, hv1⟩ := rational_approximation_of_family w hX' hS1 h_delta_nonneg_3 hδ1 h_continuous_on_4
  obtain ⟨a2, main_implication_one_holds_number_theoretic_transfer, -, global_presentation_existence_conjecture_trivial⟩ := rational_approximation_of_family w one_point_weighted_sum_probabilistic_independence_bounds hS1 h_delta_nonneg_3 hδ1 h_intro_var_36
  obtain ⟨a3, analytic_equiv_property_implication, -, h_projection⟩ := rational_approximation_finite_set w I hS1 h_delta_nonneg_3 hδ1 (hn I hI)
  obtain ⟨a_le_t_minus_invR_times_J_with_Q, ha4, -, h_four_le_v⟩ := rational_approximation_finite_set w I' hS1 h_delta_nonneg_3 hδ1 (hn I' hI')
  obtain ⟨hb1, h_sigma_tau_2⟩ := rat_smul_preservation w imaginary_part_inequality hr0 height_bound_with_discriminant_height_and_lattice_definitions hv1 hθ
  obtain ⟨hb2, h_exp_inverse⟩ := rat_smul_preservation w main_implication_one_holds_number_theoretic_transfer hr0 height_bound_with_discriminant_height_and_lattice_definitions global_presentation_existence_conjecture_trivial hT
  obtain ⟨h_growth_bound_12, h_rat_smul⟩ := rat_smul_preservation w analytic_equiv_property_implication hr0 height_bound_with_discriminant_height_and_lattice_definitions h_projection hT
  obtain ⟨h_vanishing_lift, h_rat_smul_result⟩ := rat_smul_preservation w ha4 hr0 height_bound_with_discriminant_height_and_lattice_definitions h_four_le_v hθ
  have hy : w.IsRat y₀ ((1 + 250 * 0) * S ^ 3) (B + 0 * (10 ^ 5 * w.supported_by_K_only) * S ^ 4) :=
    hy₀.mono (by norm_num) (by norm_num)
  have m0 : ω.weight_exception_sum_bound 0 fun P => dist (w.truncated_composition_in_kernel P y₀) (w.truncated_composition_in_kernel P y₀) ≤ 0 :=
    prime_weight_structure.zero_of_all ω fun P _ => by simp
  obtain ⟨c1, hc1, m1⟩ := rat_addition_with_G_bound w ω hω hS imag_lower_bound filtered_filtration hB h_log_nonneg_28 hΛ (by norm_num) hy (hb1.mono hr hh) m0 h_sigma_tau_2
  obtain ⟨c2, norm_inv_two_complex_le_one, double_poly_map⟩ :=
    rat_addition_with_G_bound w ω hω hS imag_lower_bound filtered_filtration hB h_log_nonneg_28 hΛ (by norm_num) hc1 (hb2.mono hr hh) m1 h_exp_inverse
  obtain ⟨abs_le_one_cases, hc3, ad_J_is_idempotent_cubed⟩ :=
    rat_addition_with_G_bound w ω hω hS imag_lower_bound filtered_filtration hB h_log_nonneg_28 hΛ (by norm_num) norm_inv_two_complex_le_one (h_growth_bound_12.mono hr hh) double_poly_map h_rat_smul
  obtain ⟨main_result_step_three, h_c_sq_bound, galois_division_valuation⟩ :=
    rat_addition_with_G_bound w ω hω hS imag_lower_bound filtered_filtration hB h_log_nonneg_28 hΛ (by norm_num) hc3 (h_vanishing_lift.mono hr hh) ad_J_is_idempotent_cubed h_rat_smul_result
  obtain ⟨f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := combined_polynomial_inequalities hS imag_lower_bound
  refine ⟨main_result_step_three, h_c_sq_bound.mono (by norm_num; linarith) (by norm_num; linarith), ?_⟩
  exact prime_weight_structure.weight_exception_sum_bound.mono ω galois_division_valuation (by linarith) fun P _ h => h.trans (by linarith)

end additive_combinatorics_sieve.Field.field_galois_approximation
