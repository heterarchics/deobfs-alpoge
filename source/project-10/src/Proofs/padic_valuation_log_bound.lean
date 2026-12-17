module
public import Proofs.sieve_weight_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma divisibility_from_padic_valuation {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (boolean_component_weight : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr transition_matrix_existence), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := boolean_component_weight p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma log_sq_bound_by_power_valuation_height_bounds_5_3 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma quadratic_bound_interval {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma prime_div_disc_divides_conductor {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ curve_radical_bound W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma log_sq_bound_by_n {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (1 / ((n : ℝ) + 1) / 2) := by
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h_delta_nonneg : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; linarith
  have h := log_sq_bound_by_power_valuation_height_bounds_5_3 hM h_delta_nonneg
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have heq : 16 * 2 ^ (δ / 2) / δ ^ 2 = 16 * 2 ^ (δ / 2) * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  rw [heq] at h
  have hMp : 0 ≤ M ^ (δ / 2) := by positivity
  have hn2 : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
  nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_nonneg hn2 hMp)]

theorem denominator_bound_from_components_valuation_height_bounds_5_3 : denominator_bound_from_components_valuation_height_bounds_5_2 := by
  intro int_matrix_to_complex_matrix lc C P delta_mul_integral hCoeff h_bound_25 term_fedysb h_coeff_bound_6 h_exists_8 h_2 h_main_bound h_applied_result n W L M f G θ hW hG hθ
    Ω sym_implies r hr wronskian_valuation_bounds_2 q hq zero_character_bounded_denominator
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_det_eq_6
  have hδ : 0 < δ := by positivity
  have hidx : (1 : ℝ) / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [h_det_eq_6]
    push_cast
    field_simp
    ring
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : hecke_recurrence W a := delta_mul_integral W hΔ exists_orthogonal_nilpotent_element
  have hR : divisor_bound_coefficients a := hCoeff W a hE
  obtain ⟨c, hc1, h_witness_41, next_witness⟩ := h_coeff_bound_6 W L M f a hΔ hL hM hE hf
  obtain ⟨l, ring_equiv_mul_div_identity, w_bound, h_kernel_2⟩ := h_2 M hM
  have hNM : curve_radical_bound W ∣ M := term_fedysb W M f a hΔ hE hf
  have h_not_dvd_delta : ¬ (l : ℤ) ∣ W.Δ := fun h => w_bound (dvd_trans (prime_div_disc_divides_conductor ring_equiv_mul_div_identity hΔ h) hNM)
  obtain ⟨γ, hγ, gamma_factorization⟩ := h_exists_8 W M l f a G hM hE hf hG ring_equiv_mul_div_identity w_bound h_not_dvd_delta
  obtain ⟨h_t_pos, h_div_le_self_2⟩ := quadratic_bound_interval ring_equiv_mul_div_identity.two_le ((h_bound_25 W l ring_equiv_mul_div_identity).1 h_not_dvd_delta)
  set t : ℤ := (l : ℤ) + 1 - hasse_count W l with ht
  have hmem := next_witness γ hγ I
  rw [← gamma_factorization] at hmem
  have finrank_eq_2 : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (sym_implies _).mp finrank_eq_2
  have h_omega_ne_zero : Ω ≠ 0 := by
    rintro rfl
    apply wronskian_valuation_bounds_2
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply wronskian_valuation_bounds_2
    rw [hr]
    simp
  have h_k_le_d : (c : ℝ) * t * r = k := mul_right_cancel₀ h_omega_ne_zero (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg h_t_pos.le]
  have h_abs_m_eq : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_int_approx_bound : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_abs_m_eq]
      exact h_k_le_d
    exact_mod_cast this
  have hdvd := divisibility_from_padic_valuation zero_character_bounded_denominator hm0 hr0 h_int_approx_bound hq
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [h_int_approx_bound]; simp)
  have q_in_weight_submodule : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr transition_matrix_existence) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_gap_strict : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have card_pos_2 : 0 < |Ω| := abs_pos.mpr h_omega_ne_zero
  have h_size_bound_2 : (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have final_assembly_result : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← h_k_le_d, ← h_abs_m_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have prod_nonempty : |Ω| ≠ 0 := card_pos_2.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_gap_strict, final_assembly_result]
      field_simp
    rw [heq]
    exact q_in_weight_submodule
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have omega1_relation : (0 : ℝ) < M := by linarith
  have hmb : (m : ℝ) ≤ 3 * int_matrix_to_complex_matrix * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have max_coefficient_norm : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_div_le_self_2
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (c : ℝ) * l ≤ (int_matrix_to_complex_matrix * log (2 * M)) * (lc * log (2 * M)) :=
      mul_le_mul h_witness_41 h_kernel_2 (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith)))
    have nonvanishing_log_representation := log_sq_bound_by_n hM1 n
    rw [h_abs_m_eq]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left max_coefficient_norm (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((int_matrix_to_complex_matrix * log (2 * M)) * (lc * log (2 * M))) := by linarith
      _ = 3 * int_matrix_to_complex_matrix * lc * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * int_matrix_to_complex_matrix * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
  have approx_comap_prop : ‖G 1‖ ≤ C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_main_bound 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rwa [iteratedDeriv_zero, hidx] at this
  have h_factorial_bound : (curve_radical_bound W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hNM
  have hN1 : (1 : ℝ) ≤ curve_radical_bound W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have discriminant_lower_bound : |Ω|⁻¹ ≤ P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    have h_det_bound : (Ω : ℂ) ∈ L.lattice := (sym_implies Ω).mpr ⟨1, by simp⟩
    have h1 := (h_applied_result (4 * n + 3) W hΔ exists_orthogonal_nilpotent_element).2 L hL (Ω : ℂ) h_det_bound (Complex.ofReal_ne_zero.mpr h_omega_ne_zero)
    rw [Complex.norm_real, Real.norm_eq_abs, hidx] at h1
    have h2 : (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ (curve_radical_bound W : ℝ) ^ (-(1 / 2 + δ / 4)) :=
      rpow_le_rpow_of_nonpos (by linarith) h_factorial_bound (by linarith)
    have h3 := h2.trans h1
    have norm_sum_eq_m : (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
      rw [← rpow_add omega1_relation]
      simp
    calc |Ω|⁻¹ = (M : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (-(1 / 2 + δ / 4)) * |Ω|⁻¹ := by
          rw [norm_sum_eq_m, one_mul]
      _ ≤ (M : ℝ) ^ (1 / 2 + δ / 4) * (P (4 * n + 3) * |Ω|) * |Ω|⁻¹ := by gcongr
      _ = P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
          rw [mul_assoc, mul_assoc, mul_inv_cancel₀ card_pos_2.ne', mul_one, mul_comm]
  have house_pow_le_pow_house : (M : ℝ) ^ (1 / 2 + θ + δ) =
      (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    rw [← rpow_add omega1_relation, ← rpow_add omega1_relation]
    congr 1
    ring
  have h_reduction_eq_b : (0 : ℝ) ≤ 3 * int_matrix_to_complex_matrix * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
    le_trans (Nat.cast_nonneg _) hmb
  unfold explicit_bound_coefficient
  push_cast
  calc (q : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := h_size_bound_2
    _ ≤ (3 * int_matrix_to_complex_matrix * lc * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (C 0 (4 * n + 3) * (M : ℝ) ^ (θ + δ / 4)) *
          (P (4 * n + 3) * (M : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul hmb approx_comap_prop (norm_nonneg _) h_reduction_eq_b) discriminant_lower_bound
          (inv_nonneg.mpr card_pos_2.le)
        exact mul_nonneg h_reduction_eq_b (le_trans (norm_nonneg _) approx_comap_prop)
    _ = 96 * int_matrix_to_complex_matrix * lc * ((n : ℝ) + 1) ^ 2 * C 0 (4 * n + 3) * P (4 * n + 3) *
          (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [house_pow_le_pow_house]
        ring

end valuation_height_bounds_4
