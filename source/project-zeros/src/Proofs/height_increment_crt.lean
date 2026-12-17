module
public import Proofs.shear_matrix_equidistribution
import Proofs.rational_approximation_bounds_5
import Proofs.rational_approx_sum
import Proofs.rational_approximation_bounds_3
import Proofs.rational_approximation_projection
import Proofs.projection_norm_lipschitz

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.matrix_word_data.height_increment_crt

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

structure main_hypothesis_bundle_main_sieve_estimate (S S₁ δ : ℝ) : Prop where
  h_height_lower_bound_2 : 10 ^ 9 ≤ S₁
  s1_pow_eight_le_s : S₁ ^ 8 ≤ S
  delta_lower_bound : 1 / (4 * S₁) ≤ δ
  delta_le_one_3 : δ ≤ 1
  leaf_x : ∃ ω : prime_weight_structure, S ^ 140 ≤ ω.Λ

namespace main_hypothesis_bundle_main_sieve_estimate

variable {S S₁ δ : ℝ}

theorem S1_pow_five_le_S (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) : S₁ ^ 5 ≤ S := by
  have h1 : (1 : ℝ) ≤ S₁ := by linarith [hr.h_height_lower_bound_2]
  exact le_trans (pow_le_pow_right₀ h1 (by norm_num)) hr.s1_pow_eight_le_s

theorem basic_open_set (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) :
    1 ≤ S₁ ∧ 8 * S₁ ≤ S ∧ 100 ≤ S ∧ 0 < δ ∧ 1 / S ≤ δ ∧ 1 ≤ Real.log S ∧ 1 ≤ 4 * S₁ * δ := by
  have hS₁ := hr.h_height_lower_bound_2
  have h1 : (1 : ℝ) ≤ S₁ := by linarith
  have h5 := hr.S1_pow_five_le_S
  have h4 : 8 * S₁ ≤ S₁ ^ 5 := by
    have : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ ^ 1 := (pow_one S₁).symm
        _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hS : 8 * S₁ ≤ S := h4.trans h5
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hr.delta_lower_bound
  refine ⟨h1, hS, by linarith, h_delta_nonneg_3, ?_, ?_, ?_⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity) (by linarith : 4 * S₁ ≤ S)) hr.delta_lower_bound
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · have h := hr.delta_lower_bound
    rw [div_le_iff₀ (by positivity)] at h
    linarith

theorem log_le_sqrt_bound (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) : 4 * S₁ ^ 6 * Real.log S ≤ S / 2 := by
  obtain ⟨h1, -, hS, -, -, -, -⟩ := hr.basic_open_set
  have hS₁ := hr.h_height_lower_bound_2
  have z_sub_x_ne_zero := hr.s1_pow_eight_le_s
  have hp : 0 < S₁ ^ 8 := by positivity
  have nonvanishing_log_representation : Real.log S ≤ 8 * S₁ + S / S₁ ^ 8 := by
    have e : S = S₁ ^ 8 * (S / S₁ ^ 8) := by field_simp
    have ht : 0 < S / S₁ ^ 8 := by positivity
    rw [e, Real.log_mul hp.ne' ht.ne', Real.log_pow, ← e]
    have := Real.log_le_sub_one_of_pos (show 0 < S₁ by linarith)
    have := Real.log_le_sub_one_of_pos ht
    push_cast
    linarith
  have e2 : S₁ ^ 6 * (S / S₁ ^ 8) = S / S₁ ^ 2 := by field_simp
  have reduction_coordinate_height_dichotomy : 0 ≤ S₁ ^ 6 := by positivity
  have hA : S₁ ^ 6 * Real.log S ≤ 8 * S₁ ^ 7 + S / S₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left nonvanishing_log_representation reduction_coordinate_height_dichotomy
    rw [mul_add, e2] at this
    nlinarith
  have hB : 128 * S₁ ^ 7 ≤ S₁ ^ 8 := by
    have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 7)
    calc 128 * S₁ ^ 7 ≤ S₁ * S₁ ^ 7 := this
      _ = S₁ ^ 8 := by ring
  have hC : 16 * (S / S₁ ^ 2) ≤ S := by
    rw [div_eq_mul_inv]
    have hi : S₁⁻¹ ^ 2 ≤ 1 / 16 := by
      rw [inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have : 16 * (S * (S₁ ^ 2)⁻¹) = S * (16 * (S₁ ^ 2)⁻¹) := by ring
    rw [this, ← inv_pow]
    nlinarith
  nlinarith

end main_hypothesis_bundle_main_sieve_estimate

theorem height_increment_step {S S₁ δ : ℝ} (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.approximation_sequence x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {Θ : Type} {Z : product_finite_type → Θ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {σ : ℝ}
    (hσ : 1 ≤ σ) (h_growth_2 : σ ≤ S₁) (hH : H Z ≤ σ ^ 2) {η : ℝ} (hη : 1 / S ≤ η) (eta_le_one : η ≤ 1) :
    w.approximation_sequence (x ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.leaf_x
  obtain ⟨h1, h_scaled_bound_7, hS, h_delta_nonneg_3, hinv, l_ne_one, h_basic_open⟩ := hr.basic_open_set
  have hS₁ := hr.h_height_lower_bound_2
  have h5 := hr.S1_pow_five_le_S
  have hδ1 := hr.delta_le_one_3
  obtain ⟨s, hs, theorem_aux, -⟩ := rational_approximation_of_family w.f_prime_additive one_point_weighted_sum_probabilistic_independence_bounds hσ h_delta_nonneg_3 hδ1 hH
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have h_sigma_decomposition : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ h_delta_nonneg_3]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) h_delta_nonneg_3)).trans (by linarith)
  have log_nonneg_6 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ h_delta_nonneg_3]; linarith)
  set upper_bound_nnreal := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have h_pos_product_3 : 0 ≤ upper_bound_nnreal := by positivity
  have lattice_bound : upper_bound_nnreal ≤ 100 * S₁ ^ 3 := by
    have : upper_bound_nnreal ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have h_rho_lattice_bound : ρ * upper_bound_nnreal ≤ 100 * S₁ ^ 4 := by
    calc ρ * upper_bound_nnreal ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ lattice_bound h_pos_product_3 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have rho_le_iterate : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have alg_dep_matroid_closure : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have h_lambda_nonneg_2 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := rational_approximation_sum_existence w.f_prime_additive ω hS hη eta_le_one (by linarith) (by linarith) (by linarith)
    (by linarith) h_lambda_nonneg_2 hr' (IsRat.smul w.f_prime_additive hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * upper_bound_nnreal = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have l_pos : 0 ≤ Real.log S := by linarith
    have one_minus_s_sq : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have h_sq_le_pow4 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * upper_bound_nnreal + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul h_sq_le_pow4 l_ne_one (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * upper_bound_nnreal + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) l_pos
    nlinarith
  · show dist u (x ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ o + ρ * δ + η
    have e1 := normed_smul_metric_space.op_lipschitz r (ρ • s) x (ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)
    rw [normed_smul_metric_space.dist_smul_nnreal] at e1
    have e2 := mul_le_mul_of_nonneg_left theorem_aux h_delta_bound_3
    have eval_rename_sum_inr_eq_aeval_map := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)
    nlinarith

theorem height_increment_variant {S S₁ δ : ℝ} (hr : main_hypothesis_bundle_main_sieve_estimate S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.approximation_sequence x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S) {Γ : Type} {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η)
    (eta_le_one : η ≤ 1) :
    w.approximation_sequence (preserves_truncation Z x) (R + η) (D + 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S) (o + 2 * η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.leaf_x
  obtain ⟨h1, h_scaled_bound_7, hS, -, -, l_ne_one, -⟩ := hr.basic_open_set
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (by positivity) hη
  have h_eta_5 : 1 ≤ 8 * S₁ * η := by
    have h := hη
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hinv : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) h_scaled_bound_7) hη
  have hS₁ := hr.h_height_lower_bound_2
  have h5 := hr.S1_pow_five_le_S
  set a : ℝ := 2 * S₁ / η with ha
  have ha0 : 0 ≤ a := by positivity
  have haS : a ≤ 16 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ h_cc_nonzero]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have valuation_bound_submodule_2 : 0 < N := Nat.succ_pos _
  have norm_eq_a : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have h_factorial_bound : (N : ℝ) ≤ 256 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have e1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have e2 : a ^ 2 ≤ (16 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have one_minus_s_sq : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
  have h_rank_bound : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have s_one_pow_bound : 300 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (300 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 300 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have h_contradiction : (N : ℝ) ≤ S := by linarith
  obtain ⟨u, hu, hud, -⟩ := approximation_with_local_data w.f_prime_additive ω hS hinv eta_le_one (by linarith) hD one_point_weighted_sum_probabilistic_independence_bounds hr' valuation_bound_submodule_2 h_contradiction
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt norm_eq_a
  have h_sqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast valuation_bound_submodule_2)
  have a_eta_eq : a * η = 2 * S₁ := by rw [ha]; field_simp
  have h_vf_bound : 2 * R / Real.sqrt N ≤ η := by
    rw [div_le_iff₀ h_sqrt_pos]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have l_pos : 0 ≤ Real.log S := by linarith
    have h_reduction_bound : (N : ℝ) * (R + 1) ≤ (256 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with     h0 | h0
      · exact mul_le_mul h_factorial_bound (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0     := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (256 * S₁ ^ 4 + 2)    * (S₁ + 1) := by positivity
        linarith
    have e1 : (256 * S₁ ^ 4 + 2) * (S₁   + 1) ≤ 260 * S₁ ^ 5 := by nlinarith
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_reduction_bound.trans e1)
      (by norm_num : (0 : ℝ) ≤ 4 * 10    ^ 5)) l_pos
    nlinarith
  · have e1 := field_lifting_and_implicit_function.map_is_lipschitz_projection_norm_quasirandom_bounds Z r x
    have e2 := dist_triangle u (preserves_truncation Z r) (preserves_truncation Z x)
    linarith

end spectral_character_approximation.matrix_word_data.height_increment_crt
