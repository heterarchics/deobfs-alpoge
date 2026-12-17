module
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.log_polynomial_inequalities

theorem log_linear_bound_log_polynomial_inequalities {d c S z Q : ℝ} (moller_character_formula : 0 ≤ d) (hd : d ≤ c) (hc : 100 ≤ c) (imag_lower_bound : c ^ 10 ≤ S)
    (h_log_height_nonneg_2 : 0 ≤ Real.log Q) (hQ : Real.log Q ≤ 7 * z) (h_witness_4 : z ≤ Real.sqrt S) :
    d * Real.log Q ≤ S / 2 := by
  have hc0 : 0 ≤ c := by linarith
  have hS0 : 0 ≤ S := le_trans (by positivity) imag_lower_bound
  have h1 : Real.sqrt ((c ^ 5) ^ 2) ≤ Real.sqrt S :=
    Real.sqrt_le_sqrt (by rw [← pow_mul]; exact imag_lower_bound)
  rw [Real.sqrt_sq (by positivity)] at h1
  have h4 : (10 : ℝ) ^ 8 ≤ c ^ 4 := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc 4
  have one_minus_s_sq : 14 * c ≤ c ^ 5 := by
    have : c ^ 5 = c * c ^ 4 := by ring
    rw [this]; nlinarith
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have hs0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg S
  have norm_nonneg_z : 0 ≤ 7 * z := h_log_height_nonneg_2.trans hQ
  calc d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQ h_log_height_nonneg_2 hc0
    _ ≤ c * (7 * Real.sqrt S) := by gcongr
    _ = (14 * c) * Real.sqrt S / 2 := by ring
    _ ≤ c ^ 5 * Real.sqrt S / 2 := by gcongr
    _ ≤ Real.sqrt S * Real.sqrt S / 2 := by gcongr
    _ = S / 2 := by rw [hsq]

theorem log_bound_by_G_seventh {S G AuxiliaryDataStructure z lam Y Q N d c : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ AuxiliaryDataStructure)
    (h_finrank_le_s : Real.log S ≤ AuxiliaryDataStructure) (gamma_reduced_eq : Real.log G ≤ AuxiliaryDataStructure) (subfield_gen_canonical_le : Real.log Y ≤ AuxiliaryDataStructure) (hY : 1 ≤ Y) (coordinate_satisfies_H : 1 ≤ z)
    (h_witness_4 : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (is_homogeneous_2 : S ^ 40 ≤ lam) (moller_character_formula : 0 ≤ d)
    (hd : d ≤ c) (hc1 : 1 ≤ c) (supported_by_k_3 : c ≤ AuxiliaryDataStructure) :
    N * ((S ^ 30 + 4 * c * lam * (40 * Real.sqrt (2 * d * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * d * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 10 ^ 7 * N * lam * z * AuxiliaryDataStructure ^ 5 := by
  set σ := Real.sqrt (2 * d * Real.log Q + 2) with hσ
  have h_l_bound : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have h_log_nonneg_18 : 0 ≤ d * Real.log Q := mul_nonneg moller_character_formula h_l_bound
  have hσ2 : σ ^ 2 = 2 * d * Real.log Q + 2 := Real.sq_sqrt (by nlinarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h_sigma_exists_2 : 0 < σ := by linarith
  have hc0 : 0 < c := by linarith
  have hS0 : 0 < S := by linarith
  have norm_nonneg_z : 0 < z := by linarith
  have const_in_ideal : d * Real.log Q ≤ c * (7 * z) := mul_le_mul hd hQz h_l_bound hc0.le
  have h_sigma_cond : σ ^ 2 ≤ 16 * c * z := by
    rw [hσ2]
    have : 2 ≤ 2 * c * z := by nlinarith
    nlinarith
  have h_cont_diff_log_norm : Real.log z ≤ AuxiliaryDataStructure / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log norm_nonneg_z h_witness_4
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have log_smooth : Real.log c ≤ AuxiliaryDataStructure := (Real.log_le_sub_one_of_pos hc0).trans (by linarith)
  have h_log_bound_34 : Real.log σ ≤ 2 * AuxiliaryDataStructure := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * c * z) := Real.log_le_log (by positivity) h_sigma_cond
    have h3 : Real.log (16 * c * z) = Real.log 16 + Real.log c + Real.log z := by
      rw [Real.log_mul (by positivity) norm_nonneg_z.ne', Real.log_mul (by norm_num) hc0.ne']
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have h_log_sigma_nonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have log_g_nonneg_2 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_sigma_exists_2.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with ha_def_2
  have h_poly_coeff_nonneg : 0 ≤ A := by rw [ha_def_2, hA]; linarith
  have ideal_to_etale : A ≤ 5 * AuxiliaryDataStructure := by rw [ha_def_2, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have h_delta_bound_3 : 0 ≤ ρ := by positivity
  have h_sigma_f_alg_map : 2 ≤ σ * AuxiliaryDataStructure := by
    have := mul_le_mul hσ1 hL2 (by norm_num) h_sigma_exists_2.le
    linarith
  have h_theta_bound : ρ ≤ 202 * σ * AuxiliaryDataStructure := by
    have : σ * A ≤ σ * (5 * AuxiliaryDataStructure) := mul_le_mul_of_nonneg_left ideal_to_etale h_sigma_exists_2.le
    rw [hρ]; linarith
  have h_pow_bound_5 : ρ ^ 2 ≤ 652864 * c * z * AuxiliaryDataStructure ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * AuxiliaryDataStructure) ^ 2 := pow_le_pow_left₀ h_delta_bound_3 h_theta_bound 2
    have h2 : (202 * σ * AuxiliaryDataStructure) ^ 2 = 40804 * σ ^ 2 * AuxiliaryDataStructure ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * AuxiliaryDataStructure ^ 2 ≤ 40804 * (16 * c * z) * AuxiliaryDataStructure ^ 2 := by
      have := sq_nonneg AuxiliaryDataStructure
      gcongr
    linarith
  have h_bound_plus_kappa : Real.log (2 * Y ^ 2) ≤ 3 * AuxiliaryDataStructure := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    push_cast; linarith
  have h_log_nonneg_17 : 0 ≤ Real.log (2 * Y ^ 2) := Real.log_nonneg (by nlinarith)
  have h_lam_nonneg : 0 ≤ lam := le_trans (by positivity) is_homogeneous_2
  have hcc : c * c ≤ AuxiliaryDataStructure ^ 2 := by nlinarith
  have hT : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ 7834368 * (lam * z * AuxiliaryDataStructure ^ 5) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * c * z * AuxiliaryDataStructure ^ 2) := mul_le_mul_of_nonneg_left h_pow_bound_5 h_lam_nonneg
    have h2 : lam * ρ ^ 2 * Real.log (2 * Y ^ 2) ≤ lam * (652864 * c * z * AuxiliaryDataStructure ^ 2) * (3 * AuxiliaryDataStructure) :=
      mul_le_mul h1 h_bound_plus_kappa h_log_nonneg_17 (by positivity)
    have h3 : 4 * c * (lam * (652864 * c * z * AuxiliaryDataStructure ^ 2) * (3 * AuxiliaryDataStructure)) =
        7834368 * (c * c) * (lam * z * AuxiliaryDataStructure ^ 3) := by ring
    have h4 : 7834368 * (c * c) * (lam * z * AuxiliaryDataStructure ^ 3) ≤ 7834368 * AuxiliaryDataStructure ^ 2 * (lam * z * AuxiliaryDataStructure ^ 3) := by
      have : 0 ≤ lam * z * AuxiliaryDataStructure ^ 3 := by positivity
      gcongr
    have h5 : 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2) = 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) := by ring
    have reduction_coordinate_height_dichotomy : 4 * c * (lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) ≤
        4 * c * (lam * (652864 * c * z * AuxiliaryDataStructure ^ 2) * (3 * AuxiliaryDataStructure)) := by gcongr
    have h7 : 7834368 * AuxiliaryDataStructure ^ 2 * (lam * z * AuxiliaryDataStructure ^ 3) = 7834368 * (lam * z * AuxiliaryDataStructure ^ 5) := by ring
    linarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_self_pow : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) is_homogeneous_2
  have gram_det : 32 ≤ AuxiliaryDataStructure ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 5
    norm_num at this; linarith
  have z_not_in_lattice : 32 ≤ z * AuxiliaryDataStructure ^ 5 := by
    have := mul_le_mul coordinate_satisfies_H gram_det (by norm_num) norm_nonneg_z.le
    linarith
  have z_sub_x_ne_zero : 8 * lam ≤ lam * z * AuxiliaryDataStructure ^ 5 := by
    have h1 := mul_le_mul_of_nonneg_left z_not_in_lattice h_lam_nonneg
    have h2 : lam * (z * AuxiliaryDataStructure ^ 5) = lam * z * AuxiliaryDataStructure ^ 5 := by ring
    linarith
  have h_meet_step := mul_le_mul_of_nonneg_left hT valuation_bound_submodule_2
  have h_contradiction := mul_le_mul_of_nonneg_left h_self_pow valuation_bound_submodule_2
  have n_def_eq := mul_le_mul_of_nonneg_left z_sub_x_ne_zero valuation_bound_submodule_2
  have det_diophantine : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (4 * c * lam * ρ ^ 2 * Real.log (2 * Y ^ 2)) + 3 * S ^ 30 := by ring
  have hR : 10 ^ 7 * N * lam * z * AuxiliaryDataStructure ^ 5 = 10000000 * (N * (lam * z * AuxiliaryDataStructure ^ 5)) := by ring
  have valuation_compat : N * (7834368 * (lam * z * AuxiliaryDataStructure ^ 5)) = 7834368 * (N * (lam * z * AuxiliaryDataStructure ^ 5)) := by ring
  have valuation_compat_expansion : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [valuation_compat] at h_meet_step
  rw [valuation_compat_expansion] at n_def_eq
  have hX : 0 ≤ N * (lam * z * AuxiliaryDataStructure ^ 5) := by positivity
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.log_polynomial_inequalities
