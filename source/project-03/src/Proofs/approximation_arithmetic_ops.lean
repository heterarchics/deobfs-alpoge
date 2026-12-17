import Proofs.conjugate_triple_power_sums
import Proofs.computable_diophantine_approx
import Proofs.poly_recurrence_number_field
import Proofs.lagrange_basis_uniqueness
import Proofs.recurrence_approximation
import Proofs.cesaro_mean_limits
import Proofs.polynomial_degree_bound
import Proofs.weighted_sum_nonvanishing
import Proofs.embedding_coefficient_bounds

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

section Bounded

variable {K : Type} [Field K]

theorem mul_predicate {X Y : ℝ} {x y : K} (hx : bounded_integral_element_height_and_lattice_definitions X x)
    (hy : bounded_integral_element_height_and_lattice_definitions Y y) : bounded_integral_element_height_and_lattice_definitions (X * Y) (x * y) :=
  ⟨hx.1.mul hy.1, fun σ => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2 σ))⟩

theorem approx_add_exponential_and_computability_lemmas {X Y : ℝ} {x y : K} (hx : bounded_integral_element_height_and_lattice_definitions X x)
    (hy : bounded_integral_element_height_and_lattice_definitions Y y) : bounded_integral_element_height_and_lattice_definitions (X + Y) (x + y) :=
  ⟨hx.1.add hy.1, fun σ => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem approx_sub_exponential_and_computability_lemmas {X Y : ℝ} {x y : K} (hx : bounded_integral_element_height_and_lattice_definitions X x)
    (hy : bounded_integral_element_height_and_lattice_definitions Y y) : bounded_integral_element_height_and_lattice_definitions (X + Y) (x - y) :=
  ⟨hx.1.sub hy.1, fun σ => by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem pow_predicate {X : ℝ} {x : K} (hx : bounded_integral_element_height_and_lattice_definitions X x) (n : ℕ) :
    bounded_integral_element_height_and_lattice_definitions (X ^ n) (x ^ n) :=
  ⟨hx.1.pow n, fun σ => by
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.2 σ) n⟩

variable [NumberField K]

theorem approx_ratio_lower_bound (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hX : 1 ≤ X) (hx : bounded_integral_element_height_and_lattice_definitions X x) (hx0 : x ≠ 0)
    (hy : bounded_integral_element_height_and_lattice_definitions Y y) (hy0 : y ≠ 0) : (X ^ d * Y)⁻¹ ≤ ‖σ x / σ y‖ := by
  have h_y_exists : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := h_y_exists.trans_le (hy.2 σ)
  have h_deriv_continuous : (X ^ d)⁻¹ ≤ ‖σ x‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hX hd)).trans
      (number_field_embedding_lower_bound_exponential_and_computability_lemmas σ hX hx hx0)
  have term_nzzmlr : Y⁻¹ * ‖σ y‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hY, mul_one]
    exact hy.2 σ
  rw [norm_div, le_div_iff₀ h_y_exists, mul_inv, mul_assoc]
  calc (X ^ d)⁻¹ * (Y⁻¹ * ‖σ y‖) ≤ (X ^ d)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left term_nzzmlr (inv_nonneg.mpr (pow_nonneg (by linarith) d))
    _ = (X ^ d)⁻¹ := mul_one _
    _ ≤ ‖σ x‖ := h_deriv_continuous

theorem approx_ratio_upper_bound (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hY : 1 ≤ Y) (hx : bounded_integral_element_height_and_lattice_definitions X x) (hy : bounded_integral_element_height_and_lattice_definitions Y y)
    (hy0 : y ≠ 0) : ‖σ x / σ y‖ ≤ X * Y ^ d := by
  have h_y_exists : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have h_diff_at_5 : 0 < Y ^ d := pow_pos (by linarith) d
  have h_log_height_nonneg_4 : 0 ≤ X := (norm_nonneg _).trans (hx.2 σ)
  have hy' : (Y ^ d)⁻¹ ≤ ‖σ y‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hY hd)).trans
      (number_field_embedding_lower_bound_exponential_and_computability_lemmas σ hY hy hy0)
  rw [norm_div, div_le_iff₀ h_y_exists]
  calc ‖σ x‖ ≤ X := hx.2 σ
    _ = X * Y ^ d * (Y ^ d)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h_diff_at_5.ne', mul_one]
    _ ≤ X * Y ^ d * ‖σ y‖ := mul_le_mul_of_nonneg_left hy' (mul_nonneg h_log_height_nonneg_4 h_diff_at_5.le)

theorem pow_mul_le_pow_succ {X Y T : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h_norm_le_t : X ≤ T) (h_covering_2 : Y ≤ T)
    (d : ℕ) : X ^ d * Y ≤ T ^ (d + 1) := by
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hX h_norm_le_t d) h_covering_2 hY (pow_nonneg (hX.trans h_norm_le_t) d)

theorem approx_ratio_lower_bound_T (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d)
    {X Y T : ℝ} {x y : K} (hX : 1 ≤ X) (h_norm_le_t : X ≤ T) (h_covering_2 : Y ≤ T)
    (hx : bounded_integral_element_height_and_lattice_definitions X x) (hx0 : x ≠ 0) (hy : bounded_integral_element_height_and_lattice_definitions Y y) (hy0 : y ≠ 0) :
    (T ^ (d + 1))⁻¹ ≤ ‖σ x / σ y‖ := by
  have h_y_exists : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := h_y_exists.trans_le (hy.2 σ)
  exact (inv_anti₀ (mul_pos (pow_pos (by linarith) d) hY)
    (pow_mul_le_pow_succ (by linarith) hY.le h_norm_le_t h_covering_2 d)).trans
      (approx_ratio_lower_bound σ hd hX hx hx0 hy hy0)

end Bounded

theorem one_div_pow_le_inv_pow {X : ℝ} (hX : 0 < X) (n : ℕ) : 1 / (X + 1) ^ n ≤ (X ^ n)⁻¹ := by
  rw [one_div]
  exact inv_anti₀ (pow_pos hX n) (pow_le_pow_left₀ hX.le (by linarith) n)

theorem exists_number_field_approximation {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hrec : bounded_nonzero_poly_sequence k H a u) {r : ℕ} (hr : r < double_factorial_bound_height_and_lattice_definitions k) {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (group_convolution_form : linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (D : K),
      Module.finrank ℚ K ≤ k.factorial ∧ D ≠ 0 ∧
      bounded_integral_element_height_and_lattice_definitions ((combined_bound_k_H k H : ℝ) + 1) D ∧
      ∀ i, ∃ t : K, σ t = β i ∧ bounded_integral_element_height_and_lattice_definitions ((combined_bound_k_H k H : ℝ) + 1) t ∧
        ∀ n, ∃ y : K, bounded_integral_element_height_and_lattice_definitions ((combined_bound_k_H k H : ℝ) + 1) y ∧
          (Q i).coeff n = σ y / σ D := by
  obtain ⟨K, residue_field_alg_inst, iN, σ, -, total_coeff_degree, -, aeval_gen_zero⟩ :=
    number_field_approximation_with_height_bound_is_primrec k H a u hrec
  obtain ⟨s', β', Q', D, hD0, h_param_power_bound, h_bounded_height_5, hQb, h_submodule_eq_pull⟩ := aeval_gen_zero r hr
  have hle : ((combined_bound_k_H k H : ℕ) : ℝ) ≤ (combined_bound_k_H k H : ℝ) + 1 := by
    linarith
  refine ⟨K, residue_field_alg_inst, iN, σ, D, total_coeff_degree, hD0, monotone_in_radius_height_and_lattice_definitions hle h_param_power_bound, fun i => ?_⟩
  obtain ⟨i', hβ', hQ'⟩ := uniqueness_of_representation nonvanishing_determinant_from_weighted_sum group_convolution_form h_submodule_eq_pull i
  have h_sigma_eq_beta : σ (β' i') = β i := hβ'
  have h_pderiv_ne_zero : C (σ D)⁻¹ * (Q' i').map σ = Q i := hQ'
  refine ⟨β' i', h_sigma_eq_beta, monotone_in_radius_height_and_lattice_definitions hle (h_bounded_height_5 i'), fun n =>
    ⟨(Q' i').coeff n, monotone_in_radius_height_and_lattice_definitions hle (hQb i' n), ?_⟩⟩
  rw [← h_pderiv_ne_zero, coeff_C_mul, coeff_map, inv_mul_eq_div]

theorem diophantine_approximation_bound_instance :
    diophantine_approximation_property_exponential_and_computability_lemmas (fun k H => (combined_bound_k_H k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (combined_bound_k_H k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (combined_bound_k_H k H + 1) ^ (k.factorial + 1))
      (fun k H => (5 * (combined_bound_k_H k H + 1)) ^ (2 * (k.factorial + 1)))
      (fun k H => (3 * (combined_bound_k_H k H + 1)) ^ (k.factorial + 1)) := by
  intro k H a' u hrec r hr s β Q group_convolution_form hD asymptotic_coefficient_limit hst h_log_nonneg_19
  have hcan := main_implication_chain_instance_exponential_and_computability_lemmas nonvanishing_determinant_from_weighted_sum complex_approximation_conjugate_symmetry_main
  obtain ⟨-, hq, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := hcan k H a' u hrec r hr s β Q group_convolution_form
  have hs : 0 < s := (nonzero_discriminant_implies_positive_count group_convolution_form.2.1 hD).1
  obtain ⟨i₀, hi₀, h_bound_6⟩ := existence_of_maximal_degree_index k H a' u hrec r hr s β Q group_convolution_form hs h_log_nonneg_19
  obtain ⟨he, j, hj, sieve_bound, h_nat_degree_eq_7⟩ :=
    canonical_complex_approximation_degree_bound hcan k H a' u hrec r hr s β Q group_convolution_form hs hst h_log_nonneg_19
  obtain ⟨j', -, h_nonvanish_3, finrank_eq_3, hb1, hA, l_ne_one, hlr, h_approx_cond_2⟩ :=
    degree_six_nonreal_quadratic_irrationality group_convolution_form.1 hq nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hi₀ h_bound_6 hj sieve_bound h_nat_degree_eq_7 he hD asymptotic_coefficient_limit hst h_log_nonneg_19
  obtain ⟨K, residue_field_alg_inst, iN, σ, D, total_coeff_degree, hD0, h_param_power_bound, h_condition_2⟩ := exists_number_field_approximation hrec hr group_convolution_form
  set M : ℝ := (combined_bound_k_H k H : ℝ) + 1 with matrix_def_proof
  have hM : 1 ≤ M := by
    rw [matrix_def_proof]
    linarith [(Nat.cast_nonneg (combined_bound_k_H k H) : (0 : ℝ) ≤ _)]
  have omega1_relation : 0 < M := by linarith
  obtain ⟨p, hp, hpb, hcp⟩ := h_condition_2 i₀
  obtain ⟨t, ht, product_valuation_bound_relation_valuation_construction, hct⟩ := h_condition_2 j
  obtain ⟨-, -, -, h_aeval_eq_submodule⟩ := h_condition_2 j'
  obtain ⟨a1, imaginary_part_bound_2, imaginary_part_inequality⟩ := hcp 1
  obtain ⟨a0, hcp_witness, ha0⟩ := hcp 0
  obtain ⟨x1, h_ct_witness, hx1⟩ := hct 1
  obtain ⟨x0, h_x0, hx0⟩ := hct 0
  obtain ⟨parameter_y_at_least_one, h_param_ge_one, hy1⟩ := h_aeval_eq_submodule 1
  obtain ⟨residual_vector, h_residual_2, hy0⟩ := h_aeval_eq_submodule 0
  have unitary_from_special : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hp0 : p ≠ 0 := fun h => group_convolution_form.2.1 i₀ (by rw [← hp, h, map_zero])
  have hpq_result : σ p ≠ 0 := (map_ne_zero σ).mpr hp0
  have star_coeff_eq_ratio : starRingEnd ℂ ((Q j).coeff 1) = σ parameter_y_at_least_one / σ D := by rw [← hy1, h_nonvanish_3, coeff_map]
  have h_star_coeff : starRingEnd ℂ ((Q j).coeff 0) = σ residual_vector / σ D := by rw [← hy0, h_nonvanish_3, coeff_map]
  have hasFDeriv_im_of_hasDerivAt : ∀ n, ((Q i₀).coeff n).im = 0 := fun n => by
    have h := congrArg (fun P => P.coeff n) finrank_eq_3
    simp only [coeff_map] at h
    have h2 := congrArg Complex.im h
    rw [Complex.conj_im] at h2
    linarith
  set A := ((Q i₀).coeff 1).re with ha_def_2
  set z : ℂ := -2 * starRingEnd ℂ ((Q j).coeff 1) / (A : ℂ) with z_def
  set c : ℂ := (Q j).coeff 0 * z with h_c_def_4
  obtain ⟨coordinate_satisfies_H, h_num_ne_zero, bounded_dep_constant, h_degree_cond⟩ := h_approx_cond_2 A z c rfl rfl rfl
  have h_chart_def : (A : ℂ) = σ a1 / σ D := by
    rw [← imaginary_part_inequality]
    exact Complex.ext (by simp [ha_def_2]) (by simp [hasFDeriv_im_of_hasDerivAt 1])
  have h_a1_ne_zero : a1 ≠ 0 := fun h => by
    rw [h, map_zero, zero_div] at h_chart_def
    exact h_num_ne_zero.ne' (Complex.ofReal_eq_zero.mp h_chart_def)
  have h_sigma_a1 : σ a1 ≠ 0 := (map_ne_zero σ).mpr h_a1_ne_zero
  have height_bounds_6 : x1 ≠ 0 := fun h => hb1 (by rw [hx1, h, map_zero, zero_div])
  have h_up_single : ‖(Q j).coeff 1‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx1, pow_succ']
    exact approx_ratio_upper_bound σ total_coeff_degree hM h_ct_witness h_param_power_bound hD0
  have h_norm_bound_17 : ‖(Q j).coeff 0‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx0, pow_succ']
    exact approx_ratio_upper_bound σ total_coeff_degree hM h_x0 h_param_power_bound hD0
  have derivation_valuation_transfer_from_hypotheses : ‖c‖ = ‖(Q j).coeff 0‖ := by rw [h_c_def_4, norm_mul, coordinate_satisfies_H, mul_one]
  have hMp : 0 < M ^ (k.factorial + 1) := pow_pos omega1_relation _
  refine ⟨β j / (max_abs_char_root β : ℂ), z, A, -2 * c.im, -2 * c.re,
    ((Q i₀).coeff 0).re + 2 * c.re, l_ne_one, coordinate_satisfies_H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h_degree_cond⟩
  ·
    push_cast
    rw [← matrix_def_proof]
    have ideal_restriction_norm_bound : (M ^ (k.factorial + 1))⁻¹ ≤ ‖(Q j).coeff 1‖ := by
      rw [hx1]
      exact approx_ratio_lower_bound_T σ total_coeff_degree hM le_rfl le_rfl h_ct_witness height_bounds_6 h_param_power_bound hD0
    calc 1 / (M ^ (k.factorial + 1) + 1) ≤ (M ^ (k.factorial + 1))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hMp (by linarith)
      _ ≤ ‖(Q j).coeff 1‖ := ideal_restriction_norm_bound
      _ ≤ A := by rw [hA]; linarith [norm_nonneg ((Q j).coeff 1)]
  · push_cast
    rw [← matrix_def_proof, hA]
    linarith
  · push_cast
    rw [← matrix_def_proof]
    calc |-2 * c.im| = 2 * |c.im| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [derivation_valuation_transfer_from_hypotheses]; linarith
  · push_cast
    rw [← matrix_def_proof]
    calc |-2 * c.re| = 2 * |c.re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [derivation_valuation_transfer_from_hypotheses]; linarith
  ·
    intro q hq
    push_cast
    rw [← matrix_def_proof]
    have hlq : (β j / (max_abs_char_root β : ℂ)) ^ q - 1 = σ (t ^ q - p ^ q) / σ (p ^ q) := by
      rw [← hi₀, ← hp, ← ht, map_sub, map_pow, map_pow, div_pow,
        div_sub_one (pow_ne_zero _ hpq_result)]
    have htp : t ^ q - p ^ q ≠ 0 := fun h => hlr q hq (by
      rw [← sub_eq_zero, hlq, h, map_zero, zero_div])
    have hMq : 1 ≤ M ^ q := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ q := le_self_pow₀ (by norm_num) hq.ne'
    have h_norm_le_t : M ^ q + M ^ q ≤ (3 * M) ^ q := by
      rw [mul_pow]
      nlinarith
    have h_covering_2 : M ^ q ≤ (3 * M) ^ q := pow_le_pow_left₀ omega1_relation.le (by linarith) q
    have hb := approx_ratio_lower_bound_T σ total_coeff_degree (by linarith) h_norm_le_t h_covering_2
      (approx_sub_exponential_and_computability_lemmas (pow_predicate product_valuation_bound_relation_valuation_construction q) (pow_predicate hpb q))
      htp (pow_predicate hpb q) (pow_ne_zero q hp0)
    have e : ((3 * M) ^ q) ^ (k.factorial + 1) = ((3 * M) ^ (k.factorial + 1)) ^ q := by
      rw [← pow_mul, ← pow_mul, mul_comm q]
    rw [← hlq, e] at hb
    exact (one_div_pow_le_inv_pow (pow_pos (by linarith) _) q).trans hb
  ·
    intro m kernel_nonzero
    push_cast
    rw [← matrix_def_proof]
    have hlm : (β j / (max_abs_char_root β : ℂ)) ^ m - z =
        σ (t ^ m * a1 + (parameter_y_at_least_one + parameter_y_at_least_one) * p ^ m) / σ (p ^ m * a1) := by
      rw [z_def, star_coeff_eq_ratio, h_chart_def, ← hi₀, ← hp, ← ht]
      simp only [map_add, map_mul, map_pow, div_pow]
      field_simp
      ring
    have hnum : t ^ m * a1 + (parameter_y_at_least_one + parameter_y_at_least_one) * p ^ m ≠ 0 := fun h => kernel_nonzero (by
      rw [← sub_eq_zero, hlm, h, map_zero, zero_div])
    have m_le_threshold : 1 ≤ M ^ m := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ (m + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have h_norm_le_t : M ^ m * M + (M + M) * M ^ m ≤ (3 * M) ^ (m + 1) := by
      rw [mul_pow, pow_succ M m]
      nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos (pow_pos omega1_relation m) omega1_relation).le]
    have h_covering_2 : M ^ m * M ≤ (3 * M) ^ (m + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_left₀ omega1_relation.le (by linarith) _
    have hb := approx_ratio_lower_bound_T σ total_coeff_degree (by nlinarith) h_norm_le_t h_covering_2
      (approx_add_exponential_and_computability_lemmas
        (mul_predicate (pow_predicate product_valuation_bound_relation_valuation_construction m) imaginary_part_bound_2)
        (mul_predicate (approx_add_exponential_and_computability_lemmas h_param_ge_one h_param_ge_one)
          (pow_predicate hpb m)))
      hnum (mul_predicate (pow_predicate hpb m) imaginary_part_bound_2)
      (mul_ne_zero (pow_ne_zero m hp0) h_a1_ne_zero)
    have e : ((3 * M) ^ (m + 1)) ^ (k.factorial + 1) =
        ((3 * M) ^ (k.factorial + 1)) ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm (m + 1)]
    rw [← hlm, e] at hb
    exact (one_div_pow_le_inv_pow (pow_pos (by linarith) _) (m + 1)).trans hb
  ·
    rcases bounded_dep_constant with hneg | house_zero_eq_zero_house_function_and_theta_polynomials
    · left
      push_cast
      rw [← matrix_def_proof]
      have preimage_in_domain : ((((Q i₀).coeff 0).re : ℝ) : ℂ) = (Q i₀).coeff 0 :=
        Complex.ext (by simp) (by simp [hasFDeriv_im_of_hasDerivAt 0])
      have h_star_eq : starRingEnd ℂ z = -2 * (Q j).coeff 1 / A := by
        rw [z_def]
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
      have hg0 : ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ) =
          σ (a0 * a1 - ((x0 * parameter_y_at_least_one + x0 * parameter_y_at_least_one) + (residual_vector * x1 + residual_vector * x1))) / σ (D * a1) := by
        calc ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ)
            = (Q i₀).coeff 0 + (c + starRingEnd ℂ c) := by
              rw [Complex.add_conj]
              push_cast
              rw [preimage_in_domain]
          _ = (Q i₀).coeff 0 + ((Q j).coeff 0 * z +
                starRingEnd ℂ ((Q j).coeff 0) * starRingEnd ℂ z) := by
              rw [h_c_def_4, map_mul]
          _ = σ (a0 * a1 - ((x0 * parameter_y_at_least_one + x0 * parameter_y_at_least_one) + (residual_vector * x1 + residual_vector * x1))) / σ (D * a1) := by
              rw [h_star_eq, z_def, star_coeff_eq_ratio, h_star_coeff, ha0, hx0, hx1, h_chart_def]
              simp only [map_sub, map_add, map_mul]
              field_simp
              ring
      have quadratic_form_real_part_nonnegativity : a0 * a1 - ((x0 * parameter_y_at_least_one + x0 * parameter_y_at_least_one) + (residual_vector * x1 + residual_vector * x1)) ≠ 0 := fun h => by
        rw [h, σ.map_zero, zero_div] at hg0
        exact hneg.ne (Complex.ofReal_eq_zero.mp hg0)
      have h_norm_le_t : M * M + ((M * M + M * M) + (M * M + M * M)) ≤ (5 * M) ^ 2 := by nlinarith
      have h_covering_2 : M * M ≤ (5 * M) ^ 2 := by nlinarith
      have hb := approx_ratio_lower_bound_T σ total_coeff_degree (by nlinarith) h_norm_le_t h_covering_2
        (approx_sub_exponential_and_computability_lemmas (mul_predicate hcp_witness imaginary_part_bound_2)
          (approx_add_exponential_and_computability_lemmas
            (approx_add_exponential_and_computability_lemmas (mul_predicate h_x0 h_param_ge_one)
              (mul_predicate h_x0 h_param_ge_one))
            (approx_add_exponential_and_computability_lemmas (mul_predicate h_residual_2 h_ct_witness)
              (mul_predicate h_residual_2 h_ct_witness))))
        quadratic_form_real_part_nonnegativity (mul_predicate h_param_power_bound imaginary_part_bound_2) (mul_ne_zero hD0 h_a1_ne_zero)
      rw [← hg0, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, ← pow_mul] at hb
      calc 1 / ((5 * M) ^ (2 * (k.factorial + 1)) + 1)
          ≤ ((5 * M) ^ (2 * (k.factorial + 1)))⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (pow_pos (by linarith) _) (by linarith)
        _ ≤ -(((Q i₀).coeff 0).re + 2 * c.re) := hb
    · exact Or.inr house_zero_eq_zero_house_function_and_theta_polynomials

theorem computable_diophantine_approximation_main : computable_diophantine_approximation_exponential_and_computability_lemmas := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => primrec2_pow_gaussian_theta_transformations.to_comp.comp hf hg
  have hM : Computable fun p : ℕ × ℕ => combined_bound_k_H p.1 p.2 + 1 :=
    add combined_bound_is_computable (.const 1)
  have hF : Computable fun p : ℕ × ℕ => p.1.factorial + 1 :=
    add (primrec_factorial_exponential_and_computability_lemmas.to_comp.comp Computable.fst) (.const 1)
  have ha : Computable fun p : ℕ × ℕ =>
      (combined_bound_k_H p.1 p.2 + 1) ^ (p.1.factorial + 1) := pow hM hF
  have hb : Computable fun p : ℕ × ℕ =>
      2 * (combined_bound_k_H p.1 p.2 + 1) ^ (p.1.factorial + 1) := mul (.const 2) ha
  have hg : Computable fun p : ℕ × ℕ =>
      (5 * (combined_bound_k_H p.1 p.2 + 1)) ^ (2 * (p.1.factorial + 1)) :=
    pow (mul (.const 5) hM) (mul (.const 2) hF)
  have hκ : Computable fun p : ℕ × ℕ =>
      (3 * (combined_bound_k_H p.1 p.2 + 1)) ^ (p.1.factorial + 1) :=
    pow (mul (.const 3) hM) hF
  exact ⟨fun k H => (combined_bound_k_H k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (combined_bound_k_H k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (combined_bound_k_H k H + 1) ^ (k.factorial + 1),
    fun k H => (5 * (combined_bound_k_H k H + 1)) ^ (2 * (k.factorial + 1)),
    fun k H => (3 * (combined_bound_k_H k H + 1)) ^ (k.factorial + 1), ha, hb, hb, hg, hκ,
    diophantine_approximation_bound_instance⟩

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
