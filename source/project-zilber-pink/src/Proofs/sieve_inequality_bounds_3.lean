module
public import Mathlib
public import Proofs.weighted_entropy_sections
public import Proofs.scaling_parameter_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

namespace additive_combinatorics_sieve.sieve_entropy_norm_bounds

theorem main_inequality_estimate_sieve_entropy_norm_bounds {N h_sigma_isometry T T' β ε z Λ M derivative_extension_analytic derivation_basis_derivation_wronskian_galois_invariance transfer_structure_congruence eventual_bound_exists separable_element span_of_rational_lattice derivation_approximation_framework automorphic_forms_lie_algebra box_without_Q B₁ W b₁ b₂ epsilon_param_3 iterated_power_tower_bounded_height_finiteness err E E' δ : ℝ}
    (hN : 1 ≤ N) (hn : 1 ≤ h_sigma_isometry) (hT : 100 ≤ T) (hT' : 256 * T ^ 2 ≤ T')
    (hε : 0 ≤ ε) (hz : 0 ≤ z) (hypothesis_z : z ≤ T) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (h0 : 0 ≤ span_of_rational_lattice + derivation_approximation_framework + 2 * B₁ - 2 * b₂ + b₁ + W + (2 * E + E' + 60 * δ) * iterated_power_tower_bounded_height_finiteness)
    (h_val_bound_9 : span_of_rational_lattice ≤ N * derivative_extension_analytic - N * transfer_structure_congruence + N * h_sigma_isometry * (Λ * (β / T') + 100 * ε * √z * M) + automorphic_forms_lie_algebra)
    (h_dep_2 : derivation_approximation_framework ≤ N * derivation_basis_derivation_wronskian_galois_invariance - N * eventual_bound_exists + N * h_sigma_isometry * (Λ * (β / T') + 100 * ε * √z * M) + box_without_Q)
    (hp : b₁ - 2 * b₂ ≤ N * separable_element + h_sigma_isometry * N * M * err + 2 * epsilon_param_3 * Λ)
    (hY : epsilon_param_3 ≤ 10 * T ^ 4 * (h_sigma_isometry * N)) (h_const_apply : iterated_power_tower_bounded_height_finiteness ≤ M * √(h_sigma_isometry * N * z))
    (hE : E = 2 * (ε + 1 / T') * √(h_sigma_isometry * N)) (h_k_exists_3 : E' = (T ^ 3)⁻¹ * √(h_sigma_isometry * N)) (hδ : δ = T'⁻¹)
    (h_sum_bound_4 : err ≤ 1 / (4 * T)) (h_trivial_implies_inclusion : 20 * T ^ 4 * Λ ≤ β / 2) (hX : automorphic_forms_lie_algebra + box_without_Q + 2 * B₁ + W ≤ N * β / 2) :
    transfer_structure_congruence + eventual_bound_exists - separable_element ≤ derivative_extension_analytic + derivation_basis_derivation_wronskian_galois_invariance + h_sigma_isometry * (Λ * (β / T) + 300 * ε * √z * M + M / T) + h_sigma_isometry * β := by
  have valuation_subring_integral : 0 < T := by linarith
  have h_prod_measure : 0 < T' := by have : 0 < 256 * T ^ 2 := by positivity
                                     linarith
  have ha : 1 ≤ h_sigma_isometry * N := one_le_mul_of_one_le_of_one_le hn hN
  have ha0 : 0 ≤ h_sigma_isometry * N := by linarith
  set s := √(h_sigma_isometry * N) with hs
  have hss : s * s = h_sigma_isometry * N := Real.mul_self_sqrt ha0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsa : s ≤ h_sigma_isometry * N := by nlinarith only [hss, hs0, ha]
  have log_height_upper_bound_height_bounds_and_monotonicity : √(h_sigma_isometry * N * z) = s * √z := Real.sqrt_mul ha0 z
  have norm_nonneg_z : 0 ≤ √z := Real.sqrt_nonneg z
  have hz_in_prime_comp : √z ≤ T := Real.sqrt_le_iff.mpr ⟨valuation_subring_integral.le, by nlinarith only [hypothesis_z, hT, hz]⟩
  have h_deg : 0 ≤ 2 * E + E' + 60 * δ := by rw [hE, h_k_exists_3, hδ]; positivity
  have h1 : (2 * E + E' + 60 * δ) * iterated_power_tower_bounded_height_finiteness ≤ (2 * E + E' + 60 * δ) * (M * √(h_sigma_isometry * N * z)) :=
    mul_le_mul_of_nonneg_left h_const_apply h_deg
  have h_div_le_self : 60 * (s / T') ≤ 60 * ((h_sigma_isometry * N) / T') := by
    have := div_le_div_of_nonneg_right hsa h_prod_measure.le
    linarith
  have h_m_le_z : 0 ≤ M * √z := mul_nonneg hM norm_nonneg_z
  have h2 : (2 * E + E' + 60 * δ) * (M * √(h_sigma_isometry * N * z)) ≤
      h_sigma_isometry * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by
    rw [hE, h_k_exists_3, hδ, log_height_upper_bound_height_bounds_and_monotonicity]
    have e1 : (2 * (2 * (ε + 1 / T') * s) + (T ^ 3)⁻¹ * s + 60 * T'⁻¹) * (M * (s * √z)) =
        M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (s * s) + 60 * (s / T')) := by ring
    rw [e1, hss]
    calc M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (h_sigma_isometry * N) + 60 * (s / T'))
        ≤ M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (h_sigma_isometry * N) + 60 * ((h_sigma_isometry * N) / T')) :=
          mul_le_mul_of_nonneg_left (by linarith) h_m_le_z
      _ = h_sigma_isometry * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by ring
  have h_y_lower_bound : 2 * epsilon_param_3 * Λ ≤ h_sigma_isometry * N * (β / 2) := by
    have h3 : 2 * epsilon_param_3 * Λ ≤ 2 * (10 * T ^ 4 * (h_sigma_isometry * N)) * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) hΛ
    have h4 : 2 * (10 * T ^ 4 * (h_sigma_isometry * N)) * Λ = h_sigma_isometry * N * (20 * T ^ 4 * Λ) := by ring
    have h5 : h_sigma_isometry * N * (20 * T ^ 4 * Λ) ≤ h_sigma_isometry * N * (β / 2) := mul_le_mul_of_nonneg_left h_trivial_implies_inclusion ha0
    linarith
  have h_norm_not_dvd : N * β / 2 ≤ h_sigma_isometry * N * (β / 2) := by
    have : N * β / 2 = 1 * N * (β / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by linarith)) (by linarith)
  have hsum : N * (transfer_structure_congruence + eventual_bound_exists - separable_element) ≤ N * (derivative_extension_analytic + derivation_basis_derivation_wronskian_galois_invariance) + N * h_sigma_isometry * (2 * (Λ * (β / T')) +
      M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) + h_sigma_isometry * N * β := by
    have h_one_le_max : h_sigma_isometry * N * M * err = N * h_sigma_isometry * (M * err) := by ring
    have hM2 : h_sigma_isometry * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        N * h_sigma_isometry * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have exp_nilpotent_intertiner : N * h_sigma_isometry * (2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) =
        2 * (N * h_sigma_isometry * (Λ * (β / T') + 100 * ε * √z * M)) + N * h_sigma_isometry * (M * err) +
          N * h_sigma_isometry * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have hnb : h_sigma_isometry * N * β = h_sigma_isometry * N * (β / 2) + h_sigma_isometry * N * (β / 2) := by ring
    rw [exp_nilpotent_intertiner, hnb]
    linarith [h0, h_val_bound_9, h_dep_2, hp, h1, h2, h_y_lower_bound, hX, h_norm_not_dvd, h_one_le_max, hM2]
  have commutator_in_r : 2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) ≤
      Λ * (β / T) + 300 * ε * √z * M + M / T := by
    have h_indep_family_2 : T ≤ T ^ 2 := by nlinarith only [hT]
    have hb1 : β / T' ≤ β / (2 * T) := div_le_div_of_nonneg_left hβ (by positivity) (by linarith)
    have hb2 : 2 * (Λ * (β / T')) ≤ Λ * (β / T) := by
      have : β / (2 * T) = β / T / 2 := by field_simp
      have h' := mul_le_mul_of_nonneg_left hb1 hΛ
      rw [this] at h'
      linarith
    have integral_valued_implies_bounded_denominator : √z * (64 / T') ≤ 1 / (4 * T) := by
      have : 64 / T' ≤ 64 / (256 * T ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hT'
      have h_size_bound : 64 / (256 * T ^ 2) = 1 / (4 * T) / T := by field_simp; ring
      calc √z * (64 / T') ≤ T * (64 / (256 * T ^ 2)) := mul_le_mul hz_in_prime_comp this (by positivity) valuation_subring_integral.le
        _ = 1 / (4 * T) := by rw [h_size_bound]; field_simp
    have norm_inv_two_rat_le_one : √z * (T ^ 3)⁻¹ ≤ 1 / (4 * T) := by
      have h3 : √z * (T ^ 3)⁻¹ ≤ T * (T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hz_in_prime_comp (by positivity)
      have h4 : T * (T ^ 3)⁻¹ = 1 / T / T := by field_simp
      have h5 : 1 / T / T ≤ 1 / (4 * T) := by
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]; nlinarith only [hT]
      linarith
    have hq : err + √z * (64 / T' + (T ^ 3)⁻¹) ≤ 1 / T := by
      have : 1 / T = 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) := by field_simp; ring
      have : 0 < 1 / (4 * T) := by positivity
      linarith
    have hMq : M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hq hM
    have epsilon_le_eps_mul : 0 ≤ ε * √z * M := by positivity
    have e2 : M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        204 * (ε * √z * M) + M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) := by ring
    have g_inverse_lipschitz : M / T = M * (1 / T) := by ring
    rw [e2, g_inverse_lipschitz]
    linarith
  have valuation_bound_submodule_2 : 0 < N := by linarith
  have hfin : N * (transfer_structure_congruence + eventual_bound_exists - separable_element) ≤ N * (derivative_extension_analytic + derivation_basis_derivation_wronskian_galois_invariance + h_sigma_isometry * (Λ * (β / T) + 300 * ε * √z * M + M / T) + h_sigma_isometry * β) := by
    have := mul_le_mul_of_nonneg_left commutator_in_r (by positivity : (0 : ℝ) ≤ N * h_sigma_isometry)
    linarith
  exact le_of_mul_le_mul_left hfin valuation_bound_submodule_2

theorem power_sum_bound_sieve_entropy_norm_bounds {T T' N R β G G₁ h_sigma_isometry z r : ℝ} {C_map_subtype_commutes c : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ 20)
    (hN1 : 1 ≤ N) (hN2 : N ≤ T' ^ C_map_subtype_commutes + 1) (hR : 1 ≤ R) (h_transform_set_2 : R ^ c ≤ β) (h_continuous_4 : T ^ c ≤ β)
    (hc : 200 * (C_map_subtype_commutes + 3) * (C_map_subtype_commutes + 3) ≤ c) (h_min_spec : 0 ≤ Real.log (β * G)) (hG : Real.log (β * G) ≤ 2 * T')
    (h_log_nonneg_4 : 0 ≤ Real.log (β * G₁)) (hG₁ : Real.log (β * G₁) ≤ 2 * T') (quadratic_form_real_part_nonnegativity : 0 ≤ h_sigma_isometry) (hn : h_sigma_isometry ≤ T)
    (norm_nonneg_z : 0 ≤ z) (hypothesis_z : z ≤ T) (hr0 : 0 ≤ r) (hr : r ≤ 2 * T ^ 3) :
    (N * R * T' * Real.log (β * G₁)) ^ C_map_subtype_commutes + (N * R * T' * Real.log (β * G)) ^ C_map_subtype_commutes +
        2 * (r * (2000 * (√(h_sigma_isometry * N * z) + 2))) +
        10 ^ 6 * (N * R * T') ^ (C_map_subtype_commutes + 2) * Real.log (100 * (N * R * T') ^ (C_map_subtype_commutes + 2) / T'⁻¹) ≤ N * β / 2 := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have field_descent_to_polynomial : T ^ 5 ≤ T' := by rw [hT']; exact pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  have h_mul_eq_smul : T ≤ T' := by rw [hT']; exact le_self_pow₀ analytic_approx_3 (by norm_num)
  have valuation_bound_12 : (1 : ℝ) ≤ T' := by linarith
  set Q := N * R * T' with hQ
  have h_reduction_bound : 1 ≤ N * R := one_le_mul_of_one_le_of_one_le hN1 hR
  have h_t_prime_le_q : T' ≤ Q := by rw [hQ]; nlinarith only [h_reduction_bound, valuation_bound_12]
  have h_val_integrality : N ≤ Q := by
    rw [hQ]
    have : N ≤ N * R := le_mul_of_one_le_right (by linarith) hR
    nlinarith only [this, valuation_bound_12, h_reduction_bound]
  have h_q_plus_one_bound : 1 ≤ Q := by linarith
  have h_log_height_nonneg_2 : 0 ≤ Q := by linarith
  set m := 3 * C_map_subtype_commutes + 5 with hm
  have house_pow_le_pow_house : ∀ k : ℕ, k ≤ m → Q ^ k ≤ Q ^ m := fun k hk => pow_le_pow_right₀ h_q_plus_one_bound hk
  have hX : ∀ G' : ℝ, 0 ≤ Real.log (β * G') → Real.log (β * G') ≤ 2 * T' →
      (N * R * T' * Real.log (β * G')) ^ C_map_subtype_commutes ≤ Q ^ m := by
    intro G' h0 h1
    have hb : N * R * T' * Real.log (β * G') ≤ Q ^ 3 := by
      have h2 : 2 * T' ≤ Q ^ 2 := by
        calc 2 * T' ≤ T' * T' := by nlinarith only [h_mul_eq_smul, hT]
          _ ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul h_t_prime_le_q h_t_prime_le_q (by linarith) h_log_height_nonneg_2
      calc N * R * T' * Real.log (β * G') ≤ Q * (2 * T') := mul_le_mul_of_nonneg_left h1 h_log_height_nonneg_2
        _ ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_left h2 h_log_height_nonneg_2
        _ = Q ^ 3 := by ring
    calc (N * R * T' * Real.log (β * G')) ^ C_map_subtype_commutes ≤ (Q ^ 3) ^ C_map_subtype_commutes := pow_le_pow_left₀ (by positivity) hb C_map_subtype_commutes
      _ = Q ^ (3 * C_map_subtype_commutes) := by rw [← pow_mul]
      _ ≤ Q ^ m := house_pow_le_pow_house _ (by omega)
  have h_analytic_2 := hX G₁ h_log_nonneg_4 hG₁
  have hXB := hX G h_min_spec hG
  have hB : 2 * (r * (2000 * (√(h_sigma_isometry * N * z) + 2))) ≤ 32000 * Q ^ m := by
    have hx0 : 0 ≤ h_sigma_isometry * N * z := by positivity
    have hsq : √(h_sigma_isometry * N * z) ≤ h_sigma_isometry * N * z + 1 := by
      rw [Real.sqrt_le_left] <;> nlinarith [hx0]
    have hnz : h_sigma_isometry * z ≤ T ^ 2 := by nlinarith
    have h1 : h_sigma_isometry * N * z ≤ T ^ 2 * N := by nlinarith
    have h2 : √(h_sigma_isometry * N * z) + 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have h3 : 2 * (r * (2000 * (√(h_sigma_isometry * N * z) + 2))) ≤ 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) := by
      have : 0 ≤ √(h_sigma_isometry * N * z) + 2 := by positivity
      gcongr
    have h4 : 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) = 32000 * (T ^ 5 * N) := by ring
    have h5 : T ^ 5 * N ≤ Q * Q := mul_le_mul (field_descent_to_polynomial.trans h_t_prime_le_q) h_val_integrality (by linarith) h_log_height_nonneg_2
    have reduction_coordinate_height_dichotomy : Q * Q ≤ Q ^ m := by rw [← sq]; exact house_pow_le_pow_house 2 (by omega)
    linarith
  have hW : 10 ^ 6 * Q ^ (C_map_subtype_commutes + 2) * Real.log (100 * Q ^ (C_map_subtype_commutes + 2) / T'⁻¹) ≤ 10 ^ 8 * Q ^ m := by
    have hl : Real.log (100 * Q ^ (C_map_subtype_commutes + 2) / T'⁻¹) ≤ 100 * Q ^ (C_map_subtype_commutes + 3) := by
      rw [div_inv_eq_mul]
      have hpos : 0 ≤ 100 * Q ^ (C_map_subtype_commutes + 2) * T' := by positivity
      calc Real.log (100 * Q ^ (C_map_subtype_commutes + 2) * T') ≤ 100 * Q ^ (C_map_subtype_commutes + 2) * T' := Real.log_le_self hpos
        _ ≤ 100 * Q ^ (C_map_subtype_commutes + 2) * Q := mul_le_mul_of_nonneg_left h_t_prime_le_q (by positivity)
        _ = 100 * Q ^ (C_map_subtype_commutes + 3) := by ring
    calc 10 ^ 6 * Q ^ (C_map_subtype_commutes + 2) * Real.log (100 * Q ^ (C_map_subtype_commutes + 2) / T'⁻¹)
        ≤ 10 ^ 6 * Q ^ (C_map_subtype_commutes + 2) * (100 * Q ^ (C_map_subtype_commutes + 3)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 10 ^ 8 * Q ^ (2 * C_map_subtype_commutes + 5) := by ring
      _ ≤ 10 ^ 8 * Q ^ m := mul_le_mul_of_nonneg_left (house_pow_le_pow_house _ (by omega)) (by norm_num)
  have hQb : Q ≤ 2 * R * T ^ (20 * C_map_subtype_commutes + 20) := by
    have h1 : Q ≤ (T' ^ C_map_subtype_commutes + 1) * R * T' := by
      rw [hQ]; gcongr
    have h2 : (T' ^ C_map_subtype_commutes + 1) * R * T' ≤ 2 * R * T' ^ (C_map_subtype_commutes + 1) := by
      have : 1 ≤ T' ^ C_map_subtype_commutes := one_le_pow₀ valuation_bound_12
      have e : 2 * R * T' ^ (C_map_subtype_commutes + 1) = (T' ^ C_map_subtype_commutes + T' ^ C_map_subtype_commutes) * R * T' := by ring
      rw [e]; gcongr
    have e2 : T' ^ (C_map_subtype_commutes + 1) = T ^ (20 * C_map_subtype_commutes + 20) := by rw [hT', ← pow_mul]; ring_nf
    linarith [e2 ▸ h2]
  set a := 5 + m + (20 * C_map_subtype_commutes + 20) * m with ha
  have h_witness_exists_2 : 2 * 10 ^ 9 * Q ^ m ≤ T ^ a * R ^ m := by
    have h1 : Q ^ m ≤ (2 * R * T ^ (20 * C_map_subtype_commutes + 20)) ^ m := pow_le_pow_left₀ h_log_height_nonneg_2 hQb m
    have h2 : (2 * R * T ^ (20 * C_map_subtype_commutes + 20)) ^ m = 2 ^ m * R ^ m * T ^ ((20 * C_map_subtype_commutes + 20) * m) := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have h3 : (2 : ℝ) ^ m ≤ T ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    have h4 : (2 * 10 ^ 9 : ℝ) ≤ T ^ 5 := by
      calc (2 * 10 ^ 9 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
    have e : T ^ a = T ^ 5 * T ^ m * T ^ ((20 * C_map_subtype_commutes + 20) * m) := by rw [ha, pow_add, pow_add]
    rw [e]
    calc 2 * 10 ^ 9 * Q ^ m ≤ 2 * 10 ^ 9 * (2 ^ m * R ^ m * T ^ ((20 * C_map_subtype_commutes + 20) * m)) := by
          rw [← h2]; gcongr
      _ ≤ T ^ 5 * (T ^ m * R ^ m * T ^ ((20 * C_map_subtype_commutes + 20) * m)) := by gcongr
      _ = T ^ 5 * T ^ m * T ^ ((20 * C_map_subtype_commutes + 20) * m) * R ^ m := by ring
  have hab : 2 * a ≤ c ∧ 2 * m ≤ c := by
    constructor <;> nlinarith [hc]
  have h_norm_sq : (T ^ a * R ^ m) ^ 2 ≤ β ^ 2 := by
    have h1 : (T ^ a * R ^ m) ^ 2 = T ^ (2 * a) * R ^ (2 * m) := by ring
    rw [h1, sq β]
    exact mul_le_mul ((pow_le_pow_right₀ analytic_approx_3 hab.1).trans h_continuous_4) ((pow_le_pow_right₀ hR hab.2).trans h_transform_set_2)
      (by positivity) (le_trans (by positivity) h_continuous_4)
  have beta_ne_zero : 0 ≤ β := le_trans (by positivity) h_continuous_4
  have in_ball_z_eps : T ^ a * R ^ m ≤ β := (pow_le_pow_iff_left₀ (by positivity) beta_ne_zero two_ne_zero).mp h_norm_sq
  have poly_map_ne_zero : 0 ≤ Q ^ m := by positivity
  have h_norm_not_dvd : β ≤ N * β := le_mul_of_one_le_left beta_ne_zero hN1
  linarith

theorem main_sieve_inequality_sieve_entropy_norm_bounds {σ : Type} [Fintype σ] [Nonempty σ] {Ps : Finset Nat.Primes} {N C_map_subtype_commutes c : ℕ}
    {bound_q_P block_count_with_ceil s : σ → Nat.Primes → ℝ} {minkowski_construction : Nat.Primes → ℝ}
    {T T' β ε z R derivative_extension_analytic derivation_basis_derivation_wronskian_galois_invariance r b₁ b₂ iterated_power_tower_bounded_height_finiteness epsilon_param_3 : ℝ} {sc' scale_params : sieve_parameter_context}
    (hT : 100 ≤ T) (hT' : T' = T ^ 20) (h_meet_step : T' ^ C_map_subtype_commutes ≤ N) (hN2 : (N : ℝ) ≤ T' ^ C_map_subtype_commutes + 1) (hR : 1 ≤ R)
    (h_transform_set_2 : R ^ c ≤ β) (h_continuous_4 : T ^ c ≤ β) (hc : 200 * (C_map_subtype_commutes + 3) * (C_map_subtype_commutes + 3) ≤ c)
    (one_le_exp_beta : 1 ≤ β) (log_beta_bound : Real.log β ≤ T) (injection_witness : sc'.T = T') (h_t_eq : scale_params.T = T')
    (threshold_2 : (Fintype.card σ : ℝ) ≤ T) (norm_nonneg_z : 0 ≤ z) (hypothesis_z : z ≤ T) (hε : 0 ≤ ε) (hr1 : 1 ≤ r)
    (hr : r ≤ 2 * T ^ 3) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T) (field_val_2 : ∀ P, 0 ≤ minkowski_construction P)
    (h0 : 0 ≤ N * (derivative_extension_analytic - ∑ P ∈ Ps, Real.log P * ∑ α, (bound_q_P α P - β / T' - 100 * ε * minkowski_construction P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * scale_params.G)) ^ C_map_subtype_commutes +
      (N * (derivation_basis_derivation_wronskian_galois_invariance - ∑ P ∈ Ps, Real.log P * ∑ α, (block_count_with_ceil α P - β / T' - 100 * ε * minkowski_construction P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ C_map_subtype_commutes) +
      2 * (r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2))) - 2 * b₂ + b₁ +
      10 ^ 6 * (N * R * T') ^ (C_map_subtype_commutes + 2) * Real.log (100 * (N * R * T') ^ (C_map_subtype_commutes + 2) / T'⁻¹) +
      (2 * (2 * (ε + 1 / T') * Real.sqrt (Fintype.card σ * N)) +
        (T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) + 60 * T'⁻¹) * iterated_power_tower_bounded_height_finiteness)
    (hp : b₁ - 2 * b₂ ≤ ∑ P ∈ Ps, Real.log P *
      (∑ ceil_t_pow : σ × Fin N, s ceil_t_pow.1 P * Real.log P + minkowski_construction P * (Fintype.card (σ × Fin N) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * epsilon_param_3))
    (hY : epsilon_param_3 ≤ 10 * T ^ 4 * (Fintype.card σ * N))
    (h_sum_bound_4 : 3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
      ((T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T)) ≤ 1 / (4 * T))
    (rank_exp_bound : ∑ P ∈ Ps, Real.log P ≤ 2 * T ^ 2)
    (h_const_apply : iterated_power_tower_bounded_height_finiteness ≤ ∑ P ∈ Ps, Real.log P * (minkowski_construction P * Real.sqrt (Fintype.card (σ × Fin N) * z))) :
    ∑ P ∈ Ps, Real.log P * ∑ α, (bound_q_P α P + block_count_with_ceil α P - s α P * Real.log P) ≤
      derivative_extension_analytic + derivation_basis_derivation_wronskian_galois_invariance + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
        (β / T + 300 * ε * minkowski_construction P * Real.sqrt z + minkowski_construction P / T) + Fintype.card σ * β := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have valuation_bound_12 : (1 : ℝ) ≤ T' := by rw [hT']; exact one_le_pow₀ analytic_approx_3
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ valuation_bound_12) h_meet_step
  have hn : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_t_squared_bound : 256 * T ^ 2 ≤ T' := by
    rw [hT']
    have one_le_pow_eighteen : (256 : ℝ) ≤ T ^ 18 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 18)
    have e : T ^ 20 = T ^ 18 * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right one_le_pow_eighteen (by positivity)
  have hβ : 0 ≤ β := le_trans (by positivity) h_continuous_4
  have h_log_nonneg_29 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hΛ : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => h_log_nonneg_29 P
  have hM : 0 ≤ ∑ P ∈ Ps, Real.log P * minkowski_construction P := Finset.sum_nonneg fun P _ => mul_nonneg (h_log_nonneg_29 P) (field_val_2 P)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have sum_swap : ∀ g' : σ → Nat.Primes → ℝ, ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * minkowski_construction P * Real.sqrt z) =
      ∑ P ∈ Ps, Real.log P * ∑ α, g' α P - Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * minkowski_construction P) := by
    intro g'
    calc ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * minkowski_construction P * Real.sqrt z)
        = ∑ P ∈ Ps, (Real.log P * ∑ α, g' α P - Fintype.card σ * (Real.log P * (β / T') +
            100 * ε * Real.sqrt z * (Real.log P * minkowski_construction P))) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
  have h_val_bound_9 : (N : ℝ) * (derivative_extension_analytic - ∑ P ∈ Ps, Real.log P * ∑ α, (bound_q_P α P - β / T' - 100 * ε * minkowski_construction P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * scale_params.G)) ^ C_map_subtype_commutes ≤
      N * derivative_extension_analytic - N * ∑ P ∈ Ps, Real.log P * ∑ α, bound_q_P α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * minkowski_construction P) + (N * R * T' * Real.log (β * scale_params.G)) ^ C_map_subtype_commutes := by
    rw [sum_swap bound_q_P]; ring_nf; exact le_rfl
  have h_dep_2 : (N : ℝ) * (derivation_basis_derivation_wronskian_galois_invariance - ∑ P ∈ Ps, Real.log P * ∑ α, (block_count_with_ceil α P - β / T' - 100 * ε * minkowski_construction P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ C_map_subtype_commutes ≤
      N * derivation_basis_derivation_wronskian_galois_invariance - N * ∑ P ∈ Ps, Real.log P * ∑ α, block_count_with_ceil α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * minkowski_construction P) + (N * R * T' * Real.log (β * sc'.G)) ^ C_map_subtype_commutes := by
    rw [sum_swap block_count_with_ceil]; ring_nf; exact le_rfl
  have hp' : b₁ - 2 * b₂ ≤ N * ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P +
      Fintype.card σ * N * (∑ P ∈ Ps, Real.log P * minkowski_construction P) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T))) + 2 * epsilon_param_3 * ∑ P ∈ Ps, Real.log P := by
    refine le_trans hp (le_of_eq ?_)
    have degree_le_x : ∀ P : Nat.Primes, ∑ ceil_t_pow : σ × Fin N, s ceil_t_pow.1 P * Real.log P =
        N * ∑ α, s α P * Real.log P := by
      intro P
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ P ∈ Ps, Real.log P * (∑ ceil_t_pow : σ × Fin N, s ceil_t_pow.1 P * Real.log P + minkowski_construction P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * epsilon_param_3)
        = ∑ P ∈ Ps, ((N : ℝ) * (Real.log P * ∑ α, s α P * Real.log P) +
            Fintype.card σ * N * (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) +
              10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) * ((T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T))) *
              (Real.log P * minkowski_construction P) + 2 * epsilon_param_3 * Real.log P) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [degree_le_x P, hcard]
          ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
          ring
  have h_zero_count_bound : iterated_power_tower_bounded_height_finiteness ≤ (∑ P ∈ Ps, Real.log P * minkowski_construction P) * Real.sqrt (Fintype.card σ * N * z) := by
    refine le_trans h_const_apply (le_of_eq ?_)
    rw [hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  have h_trivial_implies_inclusion : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ β / 2 := by
    have h1 := rank_exp_bound
    have h_cost_monotone : 7 ≤ c := le_trans (by nlinarith only [Nat.zero_le C_map_subtype_commutes]) hc
    have h7 : T ^ 7 ≤ β := le_trans (pow_le_pow_right₀ analytic_approx_3 h_cost_monotone) h_continuous_4
    have h2 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ 20 * T ^ 4 * (2 * T ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 40 * T ^ 6 ≤ T ^ 7 / 2 := by
      have e : T ^ 7 = T * T ^ 6 := by ring
      have reduction_coordinate_height_dichotomy : 0 < T ^ 6 := by positivity
      rw [e]; nlinarith only [reduction_coordinate_height_dichotomy, hT]
    linarith
  have approx_comap_prop : ∀ scale_params_2 : sieve_parameter_context, scale_params_2.T = T' → 0 ≤ Real.log (β * scale_params_2.G) ∧ Real.log (β * scale_params_2.G) ≤ 2 * T' := by
    intro scale_params_2 hs
    have wronskian_valuation_bounds : 1 ≤ scale_params_2.G := by linarith [scale_params_2.sc_T_lower_bound, scale_params_2.t_upper_bound]
    refine ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_exp_beta wronskian_valuation_bounds), ?_⟩
    rw [Real.log_mul (by linarith) (by linarith)]
    have he1 : scale_params_2.e ≤ 1 := le_trans scale_params_2.degree_bound_under_map_over_morphism (by rw [div_le_one (by linarith [scale_params_2.sc_T_lower_bound])]; linarith [scale_params_2.sc_T_lower_bound])
    have const_fn_bound : Real.log scale_params_2.G ≤ Real.log (scale_params_2.G / scale_params_2.e) :=
      Real.log_le_log (by linarith) (le_div_self (by linarith) scale_params_2.chain_edge_lengths_positive he1)
    have hTT' : T ≤ T' := by rw [hT']; exact le_self_pow₀ analytic_approx_3 (by norm_num)
    linarith [scale_params_2.log_ratio_le_T]
  have hX := power_sum_bound_sieve_entropy_norm_bounds (N := (N : ℝ)) (h_sigma_isometry := (Fintype.card σ : ℝ)) hT hT' hN hN2 hR h_transform_set_2 h_continuous_4 hc (approx_comap_prop sc' injection_witness).1
    (approx_comap_prop sc' injection_witness).2 (approx_comap_prop scale_params h_t_eq).1 (approx_comap_prop scale_params h_t_eq).2 (by positivity) threshold_2 norm_nonneg_z hypothesis_z (by linarith) hr
  have hfin := main_inequality_estimate_sieve_entropy_norm_bounds hN hn hT h_t_squared_bound hε norm_nonneg_z hypothesis_z hΛ hM hβ h0 h_val_bound_9 h_dep_2 hp' hY h_zero_count_bound rfl rfl rfl
    h_sum_bound_4 h_trivial_implies_inclusion hX
  have eL : ∑ P ∈ Ps, Real.log P * ∑ α, (bound_q_P α P + block_count_with_ceil α P - s α P * Real.log P) =
      ∑ P ∈ Ps, Real.log P * ∑ α, bound_q_P α P + ∑ P ∈ Ps, Real.log P * ∑ α, block_count_with_ceil α P -
        ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have modular_e6 : ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * minkowski_construction P * Real.sqrt z + minkowski_construction P / T) =
      (∑ P ∈ Ps, Real.log P) * (β / T) + 300 * ε * Real.sqrt z * (∑ P ∈ Ps, Real.log P * minkowski_construction P) +
        (∑ P ∈ Ps, Real.log P * minkowski_construction P) / T := by
    calc ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * minkowski_construction P * Real.sqrt z + minkowski_construction P / T)
        = ∑ P ∈ Ps, (Real.log P * (β / T) + 300 * ε * Real.sqrt z * (Real.log P * minkowski_construction P) +
            Real.log P * minkowski_construction P / T) := Finset.sum_congr rfl fun P _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.sum_div]
  rw [eL, modular_e6]
  exact hfin

end additive_combinatorics_sieve.sieve_entropy_norm_bounds
