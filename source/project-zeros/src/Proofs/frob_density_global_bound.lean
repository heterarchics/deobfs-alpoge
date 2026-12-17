module

public import Proofs.sieve_weighted_bounds
public import Proofs.prime_sum_expansion

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.stepped_function_inequalities

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}

omit [IsGalois ℚ L] in
theorem nonneg_stepped_function_inequalities_2 (c' : L ≃ₐ[ℚ] L) (P : ℕ) : 0 ≤ arith_frob_density L c' P := by
  unfold arith_frob_density
  split_ifs
  · positivity
  · exact le_rfl

omit [IsGalois ℚ L] in
theorem upper_bound_stepped_function_inequalities (c' : L ≃ₐ[ℚ] L) (P : ℕ) : arith_frob_density L c' P ≤ 1 := by
  unfold arith_frob_density
  split_ifs
  · by_cases hb : Nat.card {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} = 0
    · rw [hb, Nat.cast_zero, div_zero]
      exact zero_le_one
    · have := Nat.finite_of_card_ne_zero hb
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have hinj := Nat.card_le_card_of_injective
        (fun (y : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ c' P'}) =>
          (⟨y.1, y.2.1⟩ : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)}))
        (fun y z h => Subtype.ext (by simpa using congrArg Subtype.val h))
      exact_mod_cast hinj
  · exact zero_le_one

theorem sum_bound_by_card_log (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) :
    ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * (1 / ((R.L' p).P : ℝ)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
        (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := by
  have h := R.prime_sum_expansion (fun P _ => 1 / (P : ℝ))
  have h' : ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * (1 / ((R.L' p).P : ℝ)) =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', arith_frob_density L c' P * (1 / (P : ℝ)) := h
  rw [h']
  have hM : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.q0_prime.pos
  have h_log_nonneg_16 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hH : ∑ i ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (i : ℝ)) ≤ 1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := by
    have := harmonic_le_one_add_log (R.q₀ ^ 2)
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  calc ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', arith_frob_density L c' P * (1 / (P : ℝ))
      ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum
        intro P hP
        simp only [Finset.mem_filter, Finset.mem_Iic] at hP
        have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP.2.1.one_lt.le
        have log_witness_bound : Real.log P ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hP.1)
        have hinv : 0 ≤ 1 / (P : ℝ) := by positivity
        have hsum : ∑ c', arith_frob_density L c' P * (1 / (P : ℝ)) ≤
            (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
          calc ∑ c', arith_frob_density L c' P * (1 / (P : ℝ)) ≤ ∑ _c' : L ≃ₐ[ℚ] L, 1 * (1 / (P : ℝ)) :=
                Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_right (upper_bound_stepped_function_inequalities c' P) hinv
            _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
        have sum_abs_nonneg : 0 ≤ ∑ c', arith_frob_density L c' P * (1 / (P : ℝ)) :=
          Finset.sum_nonneg fun c' _ => mul_nonneg (nonneg_stepped_function_inequalities_2 c' P) hinv
        exact mul_le_mul log_witness_bound hsum sum_abs_nonneg h_log_nonneg_16
    _ ≤ ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2),
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_Iic] at hP
          exact Finset.mem_Icc.mpr ⟨hP.2.1.one_lt.le, hP.1⟩
        · intro P _ _
          exact mul_nonneg h_log_nonneg_16 (mul_nonneg hG (by positivity))
    _ = Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (P : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg h_log_nonneg_16 hG)
    _ = _ := by ring

theorem gravitational_wave_bound (G e x n a₀ iterated_schwartz_lemma_alg_closed : ℝ) (hG : 0 ≤ G) (he : 0 ≤ e) (hx : 2 ≤ x)
    (hxC : 6912 * G ^ 2 * (1 + e) ^ 2 ≤ x) (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n ≤ 2 * x) (h_last_bound_3 : 0 ≤ iterated_schwartz_lemma_alg_closed)
    (hl : iterated_schwartz_lemma_alg_closed ≤ 2 * (1 + e) * x) (ha : 0 ≤ a₀) :
    G * iterated_schwartz_lemma_alg_closed * (1 + iterated_schwartz_lemma_alg_closed) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) ≤ a₀ / (3 * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have h_valuation_bound_5 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx : Real.sqrt x ≤ x := by
    calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq hx0.le
  rw [le_div_iff₀ (by positivity)]
  have l_ne_one : 1 + iterated_schwartz_lemma_alg_closed ≤ 3 * (1 + e) * x := by nlinarith
  have hA : G * iterated_schwartz_lemma_alg_closed * (1 + iterated_schwartz_lemma_alg_closed) ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 := by
    have : iterated_schwartz_lemma_alg_closed * (1 + iterated_schwartz_lemma_alg_closed) ≤ (2 * (1 + e) * x) * (3 * (1 + e) * x) :=
      mul_le_mul hl l_ne_one (by linarith) (by positivity)
    calc G * iterated_schwartz_lemma_alg_closed * (1 + iterated_schwartz_lemma_alg_closed) = G * (iterated_schwartz_lemma_alg_closed * (1 + iterated_schwartz_lemma_alg_closed)) := by ring
      _ ≤ G * ((2 * (1 + e) * x) * (3 * (1 + e) * x)) :=                    mul_le_mul_of_nonneg_left this hG
      _ = 6 * G * (1 + e) ^ 2 * x ^ 2 := by ring
  have h_poly_coeff_nonneg : 0 ≤ G * iterated_schwartz_lemma_alg_closed * (1 + iterated_schwartz_lemma_alg_closed) := mul_nonneg (mul_nonneg hG h_last_bound_3) (by linarith)
  have hB : n ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have r_nonneg : 0 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (sq_nonneg _)) (sq_nonneg _)
  have hAB : G * iterated_schwartz_lemma_alg_closed * (1 + iterated_schwartz_lemma_alg_closed) * n ^ 2 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) :=
    mul_le_mul hA hB (sq_nonneg n) r_nonneg
  have h_support_finite_6 : G * iterated_schwartz_lemma_alg_closed * (1 + iterated_schwartz_lemma_alg_closed) * n ^ 2 * Real.sqrt x ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x :=
    mul_le_mul hAB hsx h_valuation_bound_5.le (mul_nonneg r_nonneg (by positivity))
  have hD : 0 ≤ 288 * G * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) ha) this
  have pow_le_pow_5 : x ^ 6 ≤ x ^ 27 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have multi_index_state_construction : a₀ * (x ^ 6 * (x ^ 27)⁻¹) ≤ a₀ := by
    apply mul_le_of_le_one_right ha
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ pow_le_pow_5 (by positivity)
  have h_pow_five : 0 ≤ x ^ 5 * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (by positivity) ha) this
  calc G * iterated_schwartz_lemma_alg_closed * (1 + iterated_schwartz_lemma_alg_closed) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) * (3 * Real.sqrt x)
      = G * iterated_schwartz_lemma_alg_closed * (1 + iterated_schwartz_lemma_alg_closed) * n ^ 2 * Real.sqrt x * (288 * G * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x * (288 * G * a₀ * (x ^ 27)⁻¹) :=
        mul_le_mul_of_nonneg_right h_support_finite_6 hD
    _ = (6912 * G ^ 2 * (1 + e) ^ 2) * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ x * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := mul_le_mul_of_nonneg_right hxC h_pow_five
    _ = a₀ * (x ^ 6 * (x ^ 27)⁻¹) := by ring
    _ ≤ a₀ := multi_index_state_construction

theorem local_factor_bound (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (hx : 2 ≤ tendsto_to_zero_transverse_tendsto.x) (p : R.supp) :
    8 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * (R.L' p).exponential_threshold_diophantine_approximation_main_10 ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup - (R.L' p).m₁) /
        (R.L' p).P *
      ((((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).eta_times_n1_minus_one + 1 / (((R.L' p).N₁ : ℝ) - 1)) ≤
    1 / ((R.L' p).P : ℝ) *
      (96 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ)) := by
  set E := R.L' p with hE
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have ha := R.a_nonneg
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (pow_pos (by linarith [R.lower_bound_z]) _) R.sieve_height_bound
  have ha₀ : 0 < tendsto_to_zero_transverse_tendsto.a₀ := mul_pos hh hx0
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have hq_inv : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have log_witness_bound : 0 < Real.log (E.P : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < E.P by omega))
  have h_shifted_arg_fin : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.eta_decay_rate
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
  have h_m_one_positive : (0 : ℝ) < E.m₁ := by exact_mod_cast (show 0 < E.m₁ by have := E.m_one_ge_one; omega)
  have hη : 0 < E.g.η := by
    rcases lt_or_ge 0 E.g.η with h | h
    · exact h
    · nlinarith [mul_pos (show (0 : ℝ) < E.N₁ by linarith) h_m_one_positive]
  have h_m1_eq_ceil_2 : E.m₁ = ⌈Real.log (E.P : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)⌉₊ := R.m_one_def p.1 p.2
  have log_power_bound_3 : Real.log (E.P : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30) ≤ E.m₁ := by
    rw [h_m1_eq_ceil_2]; exact Nat.le_ceil _
  have hxa : 0 < tendsto_to_zero_transverse_tendsto.x ^ (a + 30) := Real.rpow_pos_of_pos hx0 _
  have eta_bound_8 : (E.N₁ : ℝ) * E.g.η ≤ tendsto_to_zero_transverse_tendsto.x ^ (-(a + 30)) := by
    have h1 : (E.N₁ : ℝ) * E.g.η = Real.log (E.P : ℝ) / E.m₁ := by
      rw [eq_div_iff h_m_one_positive.ne', ← h_shifted_arg_fin]; ring
    rw [h1, Real.rpow_neg hx0.le, div_le_iff₀ h_m_one_positive]
    calc Real.log (E.P : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ (a + 30))⁻¹ * (Real.log (E.P : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)) := by
          field_simp
      _ ≤ (tendsto_to_zero_transverse_tendsto.x ^ (a + 30))⁻¹ * E.m₁ := mul_le_mul_of_nonneg_left log_power_bound_3 (inv_nonneg.mpr hxa.le)
  have hlen : E.eta_times_n1_minus_one ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    nlinarith
  have hlen0 : 0 ≤ E.eta_times_n1_minus_one := by
    show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
    exact mul_nonneg (by linarith) hη.le
  have hy1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have hceil : (((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) ≤ 3 * tendsto_to_zero_transverse_tendsto.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 3) by linarith)
    linarith
  have H_product_rule : (((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.eta_times_n1_minus_one ≤ 3 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) := by
    calc (((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.eta_times_n1_minus_one ≤ (3 * tendsto_to_zero_transverse_tendsto.x ^ (a + 3)) * tendsto_to_zero_transverse_tendsto.x ^ (-(a + 30)) :=
          mul_le_mul hceil (hlen.trans eta_bound_8) hlen0 (by positivity)
      _ = 3 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hx0]
          congr 2
          ring
  have e_n1_eq_ceil_pow : E.N₁ = ⌈tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30))⌉₊ := R.n_one_eq p.1 p.2
  have h_pow_le_ceil_2 : tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30)) ≤ E.N₁ := by rw [e_n1_eq_ceil_pow]; exact Nat.le_ceil _
  have h_is_integral_12 : tendsto_to_zero_transverse_tendsto.x ^ (28 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have pow_succ_step : tendsto_to_zero_transverse_tendsto.x ^ (28 : ℝ) = tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℝ) := by
    rw [show (28 : ℝ) = 1 + 27 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have height_eq_one_when_in_ring : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ (27 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h2t : 2 * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℝ) := mul_le_mul_of_nonneg_right hx (by linarith)
  have x_pow_27_le : tendsto_to_zero_transverse_tendsto.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have h3 : 2 * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) := by
      calc 2 * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ (27 : ℝ) := h2t
        _ = tendsto_to_zero_transverse_tendsto.x ^ (28 : ℝ) := pow_succ_step.symm
        _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (2 * (a + 30)) := h_is_integral_12
        _ ≤ E.N₁ := h_pow_le_ceil_2
    generalize tendsto_to_zero_transverse_tendsto.x ^ (27 : ℝ) = t at h3 height_eq_one_when_in_ring ⊢
    generalize ((E.N₁ : ℕ) : ℝ) = N at h3 ⊢
    linarith
  have hlast : 1 / ((E.N₁ : ℝ) - 1) ≤ tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) := by
    rw [Real.rpow_neg hx0.le, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) x_pow_27_le
  have hF : (((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.eta_times_n1_minus_one + 1 / ((E.N₁ : ℝ) - 1) ≤ 4 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) := by
    linarith
  have hF0 : 0 ≤ (((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.eta_times_n1_minus_one + 1 / ((E.N₁ : ℝ) - 1) := by
    have : 0 ≤ 1 / ((E.N₁ : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
    have : 0 ≤ (((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.eta_times_n1_minus_one := mul_nonneg (by positivity) hlen0
    linarith
  have ideal_restriction_norm_bound : E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) ≤ 3 * tendsto_to_zero_transverse_tendsto.a₀ := by
    have h1 : R.β * Real.exp ((((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) < tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x :=
      R.exp_bound_x p.1 p.2
    have h2 : E.g.β = R.β := R.beta_preserved p.1 p.2
    have h_ih_result_2 : E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) = E.g.β * Real.exp (((E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := rfl
    have exp_nilpotent_intertiner : Real.exp (((E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) =
        Real.exp ((((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) * Real.exp (E.N₁ * E.g.η) := by
      rw [← Real.exp_add, Nat.cast_sub E.m1_le_closure]
      congr 1
      ring
    have hB : Real.exp (E.N₁ * E.g.η) ≤ 3 := by
      have scaled_lambda_le : (E.N₁ : ℝ) * E.g.η ≤ 1 := le_trans E.eta_lower_bound (by norm_num)
      calc Real.exp (E.N₁ * E.g.η) ≤ Real.exp 1 := Real.exp_le_exp.mpr scaled_lambda_le
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hB0 := Real.exp_pos ((E.N₁ : ℝ) * E.g.η)
    have a_ne_zero : tendsto_to_zero_transverse_tendsto.a₀ = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := rfl
    rw [h_ih_result_2, exp_nilpotent_intertiner, h2, a_ne_zero, ← mul_assoc]
    nlinarith [mul_pos hh hx0]
  have hK : (0 : ℝ) ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 := by positivity
  calc 8 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁) / E.P *
        ((((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.eta_times_n1_minus_one + 1 / ((E.N₁ : ℝ) - 1))
      ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * (3 * tendsto_to_zero_transverse_tendsto.a₀) / E.P * (4 * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ)) := by
        apply mul_le_mul _ hF hF0 (div_nonneg (mul_nonneg hK (by linarith)) hq_inv.le)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ideal_restriction_norm_bound hK) hq_inv.le
    _ = 1 / (E.P : ℝ) * (96 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ)) := by
        ring

theorem sum_local_bounds_global (β₀ A a : ℝ) (K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * (R.L' p).exponential_threshold_diophantine_approximation_main_10 ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).eta_times_n1_minus_one + 1 / (((R.L' p).N₁ : ℝ) - 1))) ≤
        tendsto_to_zero_transverse_tendsto.a₀ / (3 * Real.sqrt tendsto_to_zero_transverse_tendsto.x) := by
  refine ⟨max 2 (6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + ((a + 12) * c + 10 * (a + 8))) ^ 2), ?_⟩
  intro tendsto_to_zero_transverse_tendsto R hx
  set e : ℝ := (a + 12) * c + 10 * (a + 8) with e_def
  have hx2 : 2 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) hx
  have hxC : 6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + e) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx1 : 1 ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have ha := R.a_nonneg
  have he : 0 ≤ e := add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg c)) (by linarith)
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (pow_pos (by linarith [R.lower_bound_z]) _) R.sieve_height_bound
  have ha₀ : 0 ≤ tendsto_to_zero_transverse_tendsto.a₀ := (mul_pos hh hx0).le
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hn : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x := by
    have h1 : tendsto_to_zero_transverse_tendsto.sc.n = ⌈tendsto_to_zero_transverse_tendsto.x⌉₊ := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.n_eq
    rw [h1]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have h_prime_le_2 : (R.q₀ : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ e := by
    refine R.q_le_two_x.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by norm_num))
    have : (cH : ℝ) ≤ c := by exact_mod_cast R.ch_le_c
    rw [e_def]
    nlinarith
  have zero_character_bounded_denominator : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.two_le
  have h_log_inverse_eq : Real.log R.q₀ ≤ (1 + e) * tendsto_to_zero_transverse_tendsto.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * tendsto_to_zero_transverse_tendsto.x ^ e) := Real.log_le_log (by linarith) h_prime_le_2
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have h4 : e * Real.log tendsto_to_zero_transverse_tendsto.x ≤ e * tendsto_to_zero_transverse_tendsto.x := mul_le_mul_of_nonneg_left h3 he
    nlinarith
  have w_bound_2 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h_log_nonneg_72 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ R.q0_prime.pos)
  have h_log_q0_bound_3 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ 2 * (1 + e) * tendsto_to_zero_transverse_tendsto.x := by
    rw [w_bound_2]
    nlinarith
  have h_exp_lower_bound_2 : tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) = (tendsto_to_zero_transverse_tendsto.x ^ 27)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_cast
  have valuation_compat_3 : 0 ≤ 96 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) := by
    have : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    exact mul_nonneg (mul_nonneg (by positivity) ha₀) this
  calc ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * (R.L' p).exponential_threshold_diophantine_approximation_main_10 ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).eta_times_n1_minus_one + 1 / (((R.L' p).N₁ : ℝ) - 1)))
      ≤ ∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * (1 / ((R.L' p).P : ℝ) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ))) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (local_factor_bound R hx2 p) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ = (∑ p ∈ R.min_as_double_indicator_sum, tendsto_to_zero_transverse_tendsto.w.normalized_log_norm_field_ext_galois_submodule p.1 * (1 / ((R.L' p).P : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ^ 2 * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-27 : ℝ)) :=
        mul_le_mul_of_nonneg_right (sum_bound_by_card_log R) valuation_compat_3
    _ ≤ tendsto_to_zero_transverse_tendsto.a₀ / (3 * Real.sqrt tendsto_to_zero_transverse_tendsto.x) := by
        rw [h_exp_lower_bound_2]
        exact gravitational_wave_bound _ _ _ _ _ _ hG he hx2 hxC (Nat.cast_nonneg _) hn h_log_nonneg_72 h_log_q0_bound_3 ha₀

end spectral_character_approximation.stepped_function_inequalities
