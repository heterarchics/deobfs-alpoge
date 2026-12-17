module
public import Proofs.kloosterman_sum_bounds
public import Proofs.gauss_sum_inverse_bounds
public import Proofs.product_totient_bounds

@[expose] public section

namespace gauss_sum_counting_bounds

theorem lower_bound_on_counting_function_gauss_sum_counting_bounds_2 {p l T : ℕ} (hp : p.Prime) (hl : l.Prime) (intertwining_structured_decomposition_partition_3 : 2 * p < l)
    {c₀ : ZMod p} (hc₀ : c₀ ≠ 0) (hT : p_plus_inverse_val p c₀ l * l ≤ T)
    (h_vanishing_graded : 10 * (p : ℝ) ^ 2 * (Nat.log 2 p + 2) * (2 + Real.log T) ^ 2 ≤ (l : ℝ) ^ ((1 : ℝ) / 4))
    (a₀ d₀ : ZMod p) :
    (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) ≤ count_coprime_pairs_mod_p p (p_plus_inverse_val p c₀ l * l) a₀ d₀ := by
  set c₁ := p_plus_inverse_val p c₀ l with hc_def
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  have linear_le_tower := hl.two_le
  have h_p_le_c1 : p ≤ c₁ := inverse_lower_bound p c₀ l
  have h_c1_lt : c₁ < 2 * p := inverse_upper_bound c₀ l
  have hcop : p.Coprime (c₁ * l) := coprime_inverse_times_prime hp hc₀ hl (by omega)
  have hN := Kloosterman_sum_lower_bound hp hl h_p_le_c1 (by omega) hcop a₀ d₀
  have c_one_ne_zero : 0 < c₁ := by omega
  have h_factorial_bound_2 : c₁.Coprime l :=
    ((Nat.Prime.coprime_iff_not_dvd hl).2 fun hd => absurd (Nat.le_of_dvd c_one_ne_zero hd) (by omega)).symm
  have h_sum_bound_9 : (c₁ * l).totient = c₁.totient * (l - 1) := by
    rw [Nat.totient_mul h_factorial_bound_2, Nat.totient_prime hl]
  have nonvanishing_log_representation : Nat.log 2 c₁ ≤ Nat.log 2 p + 1 := by
    have h1 : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have h2 : c₁ < 2 ^ (Nat.log 2 p + 2) := by
      rw [pow_succ]; omega
    have := Nat.log_lt_of_lt_pow c_one_ne_zero.ne' h2
    omega
  have h_z_eval : c₁ ≤ (Nat.log 2 p + 2) * c₁.totient :=
    (Nat.n_le_log2_mul_totient c₁).trans (Nat.mul_le_mul_right _ (by omega))
  set P : ℝ := (p : ℝ) with hP
  set L : ℝ := (l : ℝ) with hL
  set K : ℝ := (Nat.log 2 p : ℝ) with hK
  set C : ℝ := (c₁ : ℝ) with hC
  set F : ℝ := (c₁.totient : ℝ) with hF
  set X := Real.log T with hX
  have hP2 : (2 : ℝ) ≤ P := by rw [hP]; exact_mod_cast hp2
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have h_intro_7 : P ≤ C := by rw [hP, hC]; exact_mod_cast h_p_le_c1
  have c_le_two_p : C ≤ 2 * P := by rw [hP, hC]; exact_mod_cast h_c1_lt.le
  have l_pos : (0 : ℝ) < L := by rw [hL]; exact_mod_cast hl.pos
  have hF : P ≤ (K + 2) * F := by
    have : (c₁ : ℝ) ≤ ((Nat.log 2 p : ℕ) + 2) * (c₁.totient : ℝ) := by exact_mod_cast h_z_eval
    linarith
  have hcast : ((c₁ * l : ℕ) : ℝ) = C * L := by push_cast; ring
  have analytic_approx : (1 : ℝ) ≤ T := by
    have : 1 ≤ c₁ * l := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero c_one_ne_zero.ne' hl.ne_zero)
    exact_mod_cast this.trans hT
  have h_log_height_nonneg_2 : 0 ≤ X := Real.log_nonneg analytic_approx
  have log_height_nonneg_2 : 0 ≤ Real.log ((c₁ * l : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero c_one_ne_zero.ne' hl.ne_zero)
  have hYX : Real.log ((c₁ * l : ℕ) : ℝ) ≤ X := by
    apply Real.log_le_log (by rw [hcast]; positivity)
    exact_mod_cast hT
  set R : ℝ := L ^ ((1 : ℝ) / 4) with hR
  set S : ℝ := L ^ ((3 : ℝ) / 4) with hS
  have hSR : S * R = L := by
    rw [hS, hR, ← Real.rpow_add l_pos]; norm_num
  have r_ge_four : R ^ 4 = L := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul l_pos.le]; norm_num
  have hS0 : 0 ≤ S := by positivity
  set A : ℝ := 10 * P ^ 2 * (K + 2) * (2 + X) ^ 2 with hA
  have h_coeff_bounded_2 : A ≤ R := h_vanishing_graded
  have h_degree_bound_21 : 40 * P ^ 2 * (K + 2) ≤ A := by
    have : (4 : ℝ) ≤ (2 + X) ^ 2 := by nlinarith
    calc 40 * P ^ 2 * (K + 2) = 10 * P ^ 2 * (K + 2) * 4 := by ring
      _ ≤ A := by rw [hA]; gcongr
  have h_product_le_eta_l : 800 * P ^ 4 * (K + 2) ≤ L := by
    have h_poly_coeff_nonneg : 0 ≤ 40 * P ^ 2 * (K + 2) := by positivity
    have h1 : (40 * P ^ 2 * (K + 2)) ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ h_poly_coeff_nonneg (h_degree_bound_21.trans h_coeff_bounded_2) 4
    rw [r_ge_four] at h1
    have hK1 : 1 ≤ K + 2 := by linarith
    have hP1 : 1 ≤ P ^ 4 := one_le_pow₀ (by linarith)
    have h2 : 800 * P ^ 4 * (K + 2) ≤ (40 * P ^ 2 * (K + 2)) ^ 4 := by
      have h3 : 1 ≤ P ^ 4 * (K + 2) ^ 3 := one_le_mul_of_one_le_of_one_le hP1 (one_le_pow₀ hK1)
      have h4 : 0 ≤ P ^ 4 * (K + 2) := by positivity
      calc 800 * P ^ 4 * (K + 2) = 800 * (P ^ 4 * (K + 2)) * 1 := by ring
        _ ≤ 2560000 * (P ^ 4 * (K + 2)) * (P ^ 4 * (K + 2) ^ 3) := by gcongr; norm_num
        _ = (40 * P ^ 2 * (K + 2)) ^ 4 := by ring
    linarith
  have axiom_equivariance : 12 ≤ L := by
    have pow_k_eq_16 : (2 : ℝ) ^ 4 ≤ P ^ 4 := pow_le_pow_left₀ (by norm_num) hP2 4
    have : (800 : ℝ) * 2 ^ 4 * 2 ≤ 800 * P ^ 4 * (K + 2) := by gcongr; linarith
    linarith
  have hD0 : 0 < P * (K + 2) := by positivity
  set q : ℝ := 1 / (P * (K + 2)) with hq
  have zero_character_bounded_denominator : 0 < q := by positivity
  have hu : (L - 1) / (P * L) ≤ 1 / P - 1 / (C * L) := by
    have : 1 / (C * L) ≤ 1 / (P * L) := one_div_le_one_div_of_le (by positivity) (by gcongr)
    have e : (L - 1) / (P * L) = 1 / P - 1 / (P * L) := by field_simp
    linarith
  have hu0 : 0 ≤ (L - 1) / (P * L) := div_nonneg (by linarith) (by positivity)
  have log_bound : (L - 3) * q ≤ F * (L - 1) * (1 / P - 1 / (C * L)) ^ 2 := by
    have hF0 : 0 ≤ F := Nat.cast_nonneg _
    have h1 : F * (L - 1) * ((L - 1) / (P * L)) ^ 2 ≤ F * (L - 1) * (1 / P - 1 / (C * L)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hu 2) (mul_nonneg hF0 (by linarith))
    refine le_trans ?_ h1
    have chosen_property : q * P ^ 2 ≤ F := by
      rw [hq, div_mul_eq_mul_div, one_mul, div_le_iff₀ hD0]
      have := mul_le_mul_of_nonneg_left hF (by linarith : (0 : ℝ) ≤ P)
      linarith
    set W : ℝ := (L - 1) ^ 3 / (P ^ 2 * L ^ 2) with h_span_2
    have e : F * (L - 1) * ((L - 1) / (P * L)) ^ 2 = F * W := by
      rw [h_span_2]; field_simp
    rw [e]
    have hw : 0 ≤ W := div_nonneg (pow_nonneg (by linarith) 3) (by positivity)
    have hW : L - 3 ≤ P ^ 2 * W := by
      have e2 : P ^ 2 * W = (L - 1) ^ 3 / L ^ 2 := by
        rw [h_span_2]; field_simp
      rw [e2, le_div_iff₀ (by positivity)]
      have eval_rename_sum_inr_eq_aeval_map : (L - 1) ^ 3 = (L - 3) * L ^ 2 + (3 * L - 1) := by ring
      linarith
    calc (L - 3) * q ≤ P ^ 2 * W * q := mul_le_mul_of_nonneg_right hW zero_character_bounded_denominator.le
      _ = q * P ^ 2 * W := by ring
      _ ≤ F * W := mul_le_mul_of_nonneg_right chosen_property hw
  have fourier_parity : 2 * C * S * (2 + Real.log ((c₁ * l : ℕ) : ℝ)) ^ 2 ≤ 2 / 5 * L * q := by
    calc 2 * C * S * (2 + Real.log ((c₁ * l : ℕ) : ℝ)) ^ 2 ≤ 2 * (2 * P) * S * (2 + X) ^ 2 := by
          gcongr
      _ = 2 / 5 * S * A * q := by rw [hA, hq]; field_simp; ring
      _ ≤ 2 / 5 * S * R * q := by gcongr
      _ = 2 / 5 * L * q := by rw [mul_assoc (2 / 5 : ℝ) S R, hSR]
  have implies_euclidean_plane : C ^ 3 ≤ 1 / 100 * L * q := by
    calc C ^ 3 ≤ (2 * P) ^ 3 := by gcongr
      _ = 1 / 100 * (800 * P ^ 4 * (K + 2)) * q := by rw [hq]; field_simp; ring
      _ ≤ 1 / 100 * L * q := by gcongr
  have hgoal : L / (3 * P * (K + 2)) = L * q / 3 := by rw [hq]; field_simp
  rw [hgoal]
  refine le_trans ?_ hN
  rw [h_sum_bound_9, hcast]
  have hsub : (((c₁.totient * (l - 1) : ℕ)) : ℝ) = F * (L - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub]
  rw [hcast] at fourier_parity
  have h12 : 12 * q ≤ L * q := mul_le_mul_of_nonneg_right axiom_equivariance zero_character_bounded_denominator.le
  linarith

end gauss_sum_counting_bounds
