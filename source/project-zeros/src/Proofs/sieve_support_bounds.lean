module

public import Proofs.sieve_weighted_bounds
public import Proofs.weighted_sum_truncation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.sieve_support_properties

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_cubed_dominated_by_linear (C : ℝ) (hC : 0 < C) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * Real.log x ^ 3 ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (inv_pos.2 hC)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max x₀ 0, fun x hx => ?_⟩
  have h1 := hx₀ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg hx0] at h1
  have h3 : Real.log x ^ 3 ≤ C⁻¹ * x := le_trans (le_abs_self _) h1
  calc C * Real.log x ^ 3 ≤ C * (C⁻¹ * x) := mul_le_mul_of_nonneg_left h3 hC.le
    _ = x := by field_simp

theorem lower_bound_le_upper_bound_sieve_support_properties (sc : sieve_parameter_context) : sc.lo ≤ sc.Y := by
  have kernel_nonzero_2 : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := kernel_nonzero_2
  exact le_trans (sc.scaled_component_has P hP).1 (sc.scaled_component_has P hP).2

theorem real_power_exp_log {r : ℝ} (hr : 0 < r) (k : ℕ) : r ^ k = Real.exp (k * Real.log r) := by
  rw [Real.exp_nat_mul, Real.exp_log hr]

theorem linear_bound_by_quadratic_sieve_support_properties {x ℓ D m n : ℝ} (hℓ : 1 ≤ ℓ) (hx : 1 ≤ x) (hD : 0 ≤ D)
    (hm : m ≤ x * ℓ ^ 2 + 1) (hn : n ≤ x + 1) (h_det_norm_lower_bound : 100 * D * ℓ ^ 3 ≤ x) :
    20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) ≤ x ^ 2 := by
  have hxl : x ≤ x * ℓ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hℓ)
  have h1 : m + n + 1 ≤ 5 * (x * ℓ ^ 2) := by linarith
  have h2 : 0 ≤ D * ℓ := mul_nonneg hD (by linarith)
  calc 20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) = 20 * ((m + n + 1) * (D * ℓ)) := by ring
    _ ≤ 20 * (5 * (x * ℓ ^ 2) * (D * ℓ)) := by
      have := mul_le_mul_of_nonneg_right h1 h2
      linarith
    _ = x * (100 * D * ℓ ^ 3) := by ring
    _ ≤ x * x := mul_le_mul_of_nonneg_left h_det_norm_lower_bound (by linarith)
    _ = x ^ 2 := by ring

theorem ite_equiv :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      (∀ p : R.supp, (R.L' p).size_condition_diophantine_approximation_main_10_3 tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q ∧ (R.L' p).good_norm_condition tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((tendsto_to_zero_transverse_tendsto.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.special_primes_attached, (R.L' p).size_condition_diophantine_approximation_main_10_3 tendsto_to_zero_transverse_tendsto.sc.n R.r' tendsto_to_zero_transverse_tendsto.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).good_norm_condition tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.sc.n R.q') := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |B| + 2 + 2 * |E| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨x₁, hx₁⟩ := log_cubed_dominated_by_linear (100 * D + 1) (by positivity)
  refine ⟨max (max x₁ (Real.exp 1)) (5 + 5 * D), fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  have hx1 : x₁ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_pow_five : 5 + 5 * D ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have l_ne_one : 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have h_last_bound_3 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by linarith
  have h_det_norm_lower_bound : 100 * D * Real.log tendsto_to_zero_transverse_tendsto.x ^ 3 ≤ tendsto_to_zero_transverse_tendsto.x := by
    have h := hx₁ tendsto_to_zero_transverse_tendsto.x hx1
    have : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x ^ 3 := by positivity
    linarith
  have ha : 0 ≤ a := R.a_nonneg
  have h_card_mul_le : (1 : ℝ) ≤ cH := by exact_mod_cast R.c_h_lower_bound
  have fourier_parity : 1 ≤ E := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    rw [hE]; linarith
  have h_abs_e : |E| = E := abs_of_nonneg (by linarith)
  have q_pos_4 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.q0_prime.pos
  have hxE : 0 < tendsto_to_zero_transverse_tendsto.x ^ E := Real.rpow_pos_of_pos hx0 E
  have h_g_le_b : Real.log R.q₀ ≤ Real.log 2 + E * Real.log tendsto_to_zero_transverse_tendsto.x := by
    have h := Real.log_le_log q_pos_4 (show (R.q₀ : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ E by rw [hE]; exact R.q_le_two_x)
    rwa [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hx0] at h
  have h_log_bound_61 : E * Real.log tendsto_to_zero_transverse_tendsto.x ≤ Real.log R.q₀ := by
    have h := Real.log_le_log hxE (show tendsto_to_zero_transverse_tendsto.x ^ E ≤ (R.q₀ : ℝ) by rw [hE]; exact R.analytic_closure_bound)
    rwa [Real.log_rpow hx0] at h
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h_degree_bound_10 : 0 ≤ |B| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg (abs_nonneg B) h_last_bound_3
  have h_approx_bound_21 : 2 * Real.log R.q₀ ≤ D * Real.log tendsto_to_zero_transverse_tendsto.x := by
    rw [hD, h_abs_e]; linarith
  have h_applied_2 : Real.log tendsto_to_zero_transverse_tendsto.x ≤ E * Real.log tendsto_to_zero_transverse_tendsto.x := le_mul_of_one_le_left h_last_bound_3 fourier_parity
  have hlg : Real.log tendsto_to_zero_transverse_tendsto.x ≤ Real.log R.q₀ := le_trans h_applied_2 h_log_bound_61
  have hg0 : 0 ≤ Real.log R.q₀ := by linarith
  have h_set_eq_singleton := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite
  have jac_det_field : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.lower_bound_z
  have norm_le_one_2 : 1 ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (one_le_pow₀ jac_det_field) R.sieve_height_bound
  have hT : (100 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound
  have h_lo_le_one : 1 ≤ tendsto_to_zero_transverse_tendsto.sc.lo := by
    have h1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 (by linarith)
    exact le_trans (one_le_pow₀ h1) h_set_eq_singleton.lower_endpoint_bound
  have h_lo_bounded := lower_bound_le_upper_bound_sieve_support_properties tendsto_to_zero_transverse_tendsto.sc
  have log_height_nonneg : 0 < tendsto_to_zero_transverse_tendsto.sc.Y := by linarith
  have h_lo_nonneg_2 : 0 < tendsto_to_zero_transverse_tendsto.sc.lo := by linarith
  have log_nonneg_8 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.sc.lo := Real.log_nonneg h_lo_le_one
  have hensel_lift_result : Real.log tendsto_to_zero_transverse_tendsto.sc.lo ≤ Real.log tendsto_to_zero_transverse_tendsto.sc.Y := Real.log_le_log h_lo_nonneg_2 h_lo_bounded
  have hyw : Real.log tendsto_to_zero_transverse_tendsto.sc.Y ≤ D * Real.log tendsto_to_zero_transverse_tendsto.x := by
    have h := h_set_eq_singleton.log_y_bound_4
    have : B * Real.log tendsto_to_zero_transverse_tendsto.x ≤ |B| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_le_mul_of_nonneg_right (le_abs_self B) h_last_bound_3
    have : 0 ≤ |E| * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg (abs_nonneg E) h_last_bound_3
    rw [hD]; linarith
  have h_log_height_6 : Real.log tendsto_to_zero_transverse_tendsto.sc.lo ≤ D * Real.log tendsto_to_zero_transverse_tendsto.x := le_trans hensel_lift_result hyw
  have hw0 : 0 ≤ D * Real.log tendsto_to_zero_transverse_tendsto.x := mul_nonneg hD0 h_last_bound_3
  have zero_character_bounded_denominator : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.q := by
    have := tendsto_to_zero_transverse_tendsto.q_ne_zero_2.out
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_closure_ops := tendsto_to_zero_transverse_tendsto.x_sq_log_bound
  have h_log_ge_two_2 := tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds
  have hypothesis_15 : tendsto_to_zero_transverse_tendsto.x ^ 3 ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.q0_prime.one_lt.le)
    have h2 : tendsto_to_zero_transverse_tendsto.x ^ (3 : ℕ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h3 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact le_trans h2 (le_trans (le_mul_of_one_le_left h3 h1) R.z_upper_bound)
  have hx3 : 3 * tendsto_to_zero_transverse_tendsto.x ^ 2 + 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 := by
    have h1 : 5 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 1 ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := one_le_pow₀ (by linarith)
    calc 3 * tendsto_to_zero_transverse_tendsto.x ^ 2 + 1 ≤ 5 * tendsto_to_zero_transverse_tendsto.x ^ 2 := by linarith
      _ ≤ tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x ^ 2 := h1
      _ = tendsto_to_zero_transverse_tendsto.x ^ 3 := by ring
  have h_inj_2 : R.Z ≤ R.Z ^ 5 := le_self_pow₀ jac_det_field (by norm_num)
  have hZ2 : R.Z ≤ R.Z ^ 2 := le_self_pow₀ jac_det_field (by norm_num)
  have interpolation_uniqueness : tendsto_to_zero_transverse_tendsto.sc.n = ⌈tendsto_to_zero_transverse_tendsto.x⌉₊ := h_set_eq_singleton.n_eq
  have module_map_preserves_step_bound : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x + 1 := by rw [interpolation_uniqueness]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hn_ge : tendsto_to_zero_transverse_tendsto.x ≤ (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) := by rw [interpolation_uniqueness]; exact Nat.le_ceil _
  have place_log_nonpos : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2)).le
  have construction_bound := linear_bound_by_quadratic_sieve_support_properties l_ne_one (by linarith : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x) hD0 place_log_nonpos module_map_preserves_step_bound h_det_norm_lower_bound
  have hmw : 0 ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * (D * Real.log tendsto_to_zero_transverse_tendsto.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have norm_sq_bound_6 : 0 ≤ (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * (D * Real.log tendsto_to_zero_transverse_tendsto.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have monomial_degree_lt : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.sc.Y ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * (D * Real.log tendsto_to_zero_transverse_tendsto.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hny : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.sc.Y ≤ tendsto_to_zero_transverse_tendsto.sc.n * (D * Real.log tendsto_to_zero_transverse_tendsto.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hng : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) * Real.log R.q₀ ≤ tendsto_to_zero_transverse_tendsto.sc.n * (D * Real.log tendsto_to_zero_transverse_tendsto.x) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have h_q_lt_q0 : Q < R.q₀ := lt_of_le_of_lt R.q_le_k0 R.k0_lt_q0
  have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast R.prime_q.pos
  have h_l_bound : Real.log Q ≤ Real.log R.q₀ := Real.log_le_log q_pos_3 (by exact_mod_cast h_q_lt_q0.le)
  have h_q_prime_eq : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n := by
    simp only [full_sieve_construction.q']; push_cast; ring
  have q_norm_bound_2 : (R.q' : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := by
    rw [h_q_prime_eq]
    have h := R.q_bound
    have h1 : 1 ≤ tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := one_le_pow₀ h_lo_le_one
    have h2 : 0 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n := by positivity
    calc (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * 1 := by ring
      _ ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ tendsto_to_zero_transverse_tendsto.q := h
  have q_prime_le_q : R.q' ≤ tendsto_to_zero_transverse_tendsto.q := by exact_mod_cast q_norm_bound_2
  have hq_bound : 0 < (Q : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := mul_pos q_pos_3 (pow_pos h_lo_nonneg_2 3)
  have closure_bound : ∀ X : ℝ, X * ((Q : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) ≤ tendsto_to_zero_transverse_tendsto.q → X < R.q' := by
    intro X hX
    have h := R.h_q_bound
    have e : (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 =
        ((Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n) * ((Q : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) := by ring
    rw [e] at h
    rw [h_q_prime_eq]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hX h) hq_bound.le
  have h_log_eq_2 : (Q : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 = Real.exp (Real.log Q + 3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo) := by
    rw [Real.exp_add, Real.exp_log q_pos_3, real_power_exp_log h_lo_nonneg_2]
    norm_num
  have eq : (tendsto_to_zero_transverse_tendsto.q : ℝ) = Real.exp (Real.log tendsto_to_zero_transverse_tendsto.q) := (Real.exp_log zero_character_bounded_denominator).symm
  have pf : ∀ p : R.supp, (5 : ℝ) ≤ ((R.L' p).P : ℝ) ∧ ((R.L' p).P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 ∧
      ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 2 ∧ (R.L' p).sc.Y = tendsto_to_zero_transverse_tendsto.sc.Y ∧
      ((R.L' p).top : ℝ) = ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
    intro p
    have h5 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).lower_bound_on_M
    have hmem := (R.mem_supp p.1).1 p.2
    have h_subset_span : (R.L' p).P ≤ R.q₀ ^ 2 := by
      show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
      rcases hmem with h | h
      · exact h.2
      · rw [h]; exact le_trans h_q_lt_q0.le (Nat.le_self_pow two_ne_zero _)
    refine ⟨by exact_mod_cast h5, by exact_mod_cast h_subset_span, ?_, R.Y'_eq, Nat.cast_pow _ _⟩
    calc ((R.L' p).Υ : ℝ) = (((p.1.1.P : ℕ) : ℝ)) ^ (R.pl p.1 p.2).υ := Nat.cast_pow _ _
      _ ≤ _ := by rw [← R.h_lo_eq]; exact (R.pl p.1 p.2).h_pow_le_mul_lo_sq
  have restrict_to_left_component : ∀ p : R.supp, 0 < ((R.L' p).P : ℝ) ∧ 1 ≤ Real.log ((R.L' p).P : ℝ) ∧
      Real.log ((R.L' p).P : ℝ) ≤ D * Real.log tendsto_to_zero_transverse_tendsto.x ∧
      (∀ k : ℕ, ((R.L' p).Υ : ℝ) ^ k ≤
        Real.exp (k * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo))) := by
    intro p
    obtain ⟨lam_pow_bound, h_pow_bound_8, lo_sq_bound, -, -⟩ := pf p
    have hq_inv : (0 : ℝ) < (R.L' p).P := by linarith
    refine ⟨hq_inv, ?_, ?_, ?_⟩
    · have he : Real.exp 1 ≤ 5 := by
        have := Real.exp_one_lt_d9
        norm_num at this
        linarith
      have := Real.log_le_log (Real.exp_pos 1) (le_trans he lam_pow_bound)
      rwa [Real.log_exp] at this
    · have h := Real.log_le_log hq_inv h_pow_bound_8
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    · intro k
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 2 := lo_sq_bound
        _ = Real.exp (Real.log ((R.L' p).P : ℝ) + 2 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo) := by
          rw [Real.exp_add, Real.exp_log hq_inv, real_power_exp_log h_lo_nonneg_2 2]; norm_num
  have supp_bound : ∀ p : R.supp, (tendsto_to_zero_transverse_tendsto.q : ℝ) * (R.L' p).Υ ≤
      Real.exp (Real.log tendsto_to_zero_transverse_tendsto.q + (Real.log ((R.L' p).P : ℝ) + 2 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo)) := by
    intro p
    obtain ⟨-, -, -, h_left_component⟩ := restrict_to_left_component p
    have h := h_left_component 1
    rw [pow_one, Nat.cast_one, one_mul] at h
    rw [Real.exp_add, Real.exp_log zero_character_bounded_denominator]
    exact mul_le_mul_of_nonneg_left h zero_character_bounded_denominator.le
  have h_q_le_top : ∀ p : R.supp, tendsto_to_zero_transverse_tendsto.q * (R.L' p).Υ ≤ (R.L' p).top := by
    intro p
    obtain ⟨hq_inv, h_val_lt_one_7, h_representation, -⟩ := restrict_to_left_component p
    obtain ⟨-, -, -, -, htop⟩ := pf p
    have hc : R.Z ^ 5 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (R.Z ^ 5 - 1) * 1 ≤ (R.Z ^ 5 - 1) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_left h_val_lt_one_7 (by linarith)
    have h2 : R.Z ^ 5 * Real.log ((R.L' p).P : ℝ) ≤ (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    have : (tendsto_to_zero_transverse_tendsto.q : ℝ) * (R.L' p).Υ ≤ (R.L' p).top := by
      rw [htop, real_power_exp_log hq_inv]
      refine le_trans (supp_bound p) (Real.exp_le_exp.2 ?_)
      linarith
    exact_mod_cast this
  have h_bound_101 : ∀ p : R.supp, (tendsto_to_zero_transverse_tendsto.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2) := by
    intro p
    obtain ⟨-, -, h_representation, -⟩ := restrict_to_left_component p
    refine le_trans (supp_bound p) (Real.exp_le_exp.2 ?_)
    linarith
  have h_degree_bound_31 : ∀ p : R.supp, R.q' * (R.L' p).Υ ≤ (R.L' p).top :=
    fun p => le_trans (Nat.mul_le_mul_right _ q_prime_le_q) (h_q_le_top p)
  have h_suppm_lt_q_prime : ∀ p : R.supp, (R.L' p).sc.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
    intro p
    obtain ⟨-, -, h_representation, h_left_component⟩ := restrict_to_left_component p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    rw [hY]
    apply closure_bound
    rw [h_log_eq_2, real_power_exp_log log_height_nonneg]
    calc Real.exp (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log tendsto_to_zero_transverse_tendsto.sc.Y) * ((R.L' p).Υ : ℝ) ^ 2 *
          Real.exp (Real.log Q + 3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo)
        ≤ Real.exp (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log tendsto_to_zero_transverse_tendsto.sc.Y) *
          Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo)) *
          Real.exp (Real.log Q + 3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo) := by
          gcongr; exact_mod_cast h_left_component 2
      _ ≤ Real.exp (Real.log tendsto_to_zero_transverse_tendsto.q) := by
          rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
      _ = tendsto_to_zero_transverse_tendsto.q := Real.exp_log zero_character_bounded_denominator
  have b_sub_linear : ∀ p : R.supp, (R.L' p).P ^ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) * (R.L' p).Υ ^ 2 ≤ R.q' := by
    intro p
    obtain ⟨hq_inv, h_val_lt_one_7, h_representation, h_left_component⟩ := restrict_to_left_component p
    have hd : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by exact_mod_cast Nat.div_le_self _ _
    have factorial_smul_divided_power : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * (D * Real.log tendsto_to_zero_transverse_tendsto.x) :=
      le_trans (mul_le_mul_of_nonneg_right hd (by linarith))
        (mul_le_mul_of_nonneg_left h_representation (Nat.cast_nonneg _))
    have : ((R.L' p).P : ℝ) ^ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply closure_bound
      rw [h_log_eq_2, real_power_exp_log hq_inv]
      calc Real.exp (((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo)
          ≤ Real.exp (((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo) := by
            gcongr; exact_mod_cast h_left_component 2
        _ ≤ Real.exp (Real.log tendsto_to_zero_transverse_tendsto.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = tendsto_to_zero_transverse_tendsto.q := Real.exp_log zero_character_bounded_denominator
    exact_mod_cast this.le
  refine ⟨fun p => ⟨?_, ?_, h_degree_bound_31 p, h_bound_101 p⟩, fun p hp => ?_, fun p hp => ?_⟩
  ·
    obtain ⟨hq_inv, h_val_lt_one_7, h_representation, h_left_component⟩ := restrict_to_left_component p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    unfold main_structure_spectral_character_approximation.size_condition_diophantine_approximation_main_10_3
    refine ⟨?_, ?_, Or.inl (h_q_le_top p)⟩
    · rw [hY, real_power_exp_log log_height_nonneg]
      calc Real.exp (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log tendsto_to_zero_transverse_tendsto.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log tendsto_to_zero_transverse_tendsto.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo)) := by
            gcongr; exact_mod_cast h_left_component 4
        _ ≤ Real.exp (Real.log tendsto_to_zero_transverse_tendsto.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = tendsto_to_zero_transverse_tendsto.q := Real.exp_log zero_character_bounded_denominator
    · have hmp : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * (D * Real.log tendsto_to_zero_transverse_tendsto.x) :=
        mul_le_mul_of_nonneg_left h_representation (Nat.cast_nonneg _)
      have : ((R.L' p).P : ℝ) ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * ((R.L' p).Υ : ℝ) ^ 4 ≤ tendsto_to_zero_transverse_tendsto.q := by
        rw [real_power_exp_log hq_inv]
        calc Real.exp (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 4
            ≤ Real.exp (tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log ((R.L' p).P : ℝ)) *
              Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo)) := by
              gcongr; exact_mod_cast h_left_component 4
          _ ≤ Real.exp (Real.log tendsto_to_zero_transverse_tendsto.q) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
          _ = tendsto_to_zero_transverse_tendsto.q := Real.exp_log zero_character_bounded_denominator
      exact_mod_cast this
  ·
    unfold main_structure_spectral_character_approximation.good_norm_condition
    exact ⟨(h_suppm_lt_q_prime p).le, b_sub_linear p, Or.inl (h_degree_bound_31 p)⟩
  ·
    have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
    obtain ⟨hq_inv, h_val_lt_one_7, h_representation, h_left_component⟩ := restrict_to_left_component p
    obtain ⟨-, -, lo_sq_bound, hY, -⟩ := pf p
    have hQP : ((R.L' p).P : ℝ) = Q := by
      show ((p.1.1.P : ℕ) : ℝ) = Q
      exact_mod_cast hPQ
    unfold main_structure_spectral_character_approximation.size_condition_diophantine_approximation_main_10_3
    refine ⟨?_, ?_, Or.inl (h_q_le_top p)⟩
    · rw [hY, real_power_exp_log log_height_nonneg]
      calc Real.exp (tendsto_to_zero_transverse_tendsto.sc.n * Real.log tendsto_to_zero_transverse_tendsto.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (tendsto_to_zero_transverse_tendsto.sc.n * Real.log tendsto_to_zero_transverse_tendsto.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo)) := by
            gcongr; exact_mod_cast h_left_component 4
        _ ≤ Real.exp (Real.log tendsto_to_zero_transverse_tendsto.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = tendsto_to_zero_transverse_tendsto.q := Real.exp_log zero_character_bounded_denominator
    · have h_j_bound_2 : (Q : ℝ) ^ 4 * tendsto_to_zero_transverse_tendsto.sc.lo ^ 5 ≤ (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n := by
        rw [real_power_exp_log q_pos_3, real_power_exp_log h_lo_nonneg_2, real_power_exp_log q_pos_4, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : tendsto_to_zero_transverse_tendsto.x * Real.log R.q₀ ≤ tendsto_to_zero_transverse_tendsto.sc.n * Real.log R.q₀ := mul_le_mul_of_nonneg_right hn_ge hg0
        have h2 : (tendsto_to_zero_transverse_tendsto.x - 4) * Real.log tendsto_to_zero_transverse_tendsto.x ≤ (tendsto_to_zero_transverse_tendsto.x - 4) * Real.log R.q₀ :=
          mul_le_mul_of_nonneg_left hlg (by linarith)
        have h3 : 5 * D * Real.log tendsto_to_zero_transverse_tendsto.x ≤ (tendsto_to_zero_transverse_tendsto.x - 4) * Real.log tendsto_to_zero_transverse_tendsto.x :=
          mul_le_mul_of_nonneg_right (by linarith) h_last_bound_3
        push_cast
        linarith
      have h_l_prime_bound : ((R.L' p).Υ : ℝ) ≤ Q * tendsto_to_zero_transverse_tendsto.sc.lo ^ 2 := by rw [← hQP]; exact lo_sq_bound
      have hn3 : 0 ≤ (Q : ℝ) ^ R.r' * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := mul_nonneg (by positivity) (pow_nonneg h_lo_nonneg_2.le 3)
      have : ((R.L' p).P : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ tendsto_to_zero_transverse_tendsto.q := by
        rw [hQP]
        calc (Q : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ (Q : ℝ) ^ R.r' * ((Q : ℝ) * tendsto_to_zero_transverse_tendsto.sc.lo ^ 2) ^ 4 := by
              gcongr
          _ = ((Q : ℝ) ^ R.r' * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) * ((Q : ℝ) ^ 4 * tendsto_to_zero_transverse_tendsto.sc.lo ^ 5) := by ring
          _ ≤ ((Q : ℝ) ^ R.r' * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n := mul_le_mul_of_nonneg_left h_j_bound_2 hn3
          _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := by ring
          _ ≤ tendsto_to_zero_transverse_tendsto.q := R.q_bound
      exact_mod_cast this
  ·
    obtain ⟨hq_inv, h_val_lt_one_7, h_representation, h_left_component⟩ := restrict_to_left_component p
    have h_prime_q_zero : ((R.L' p).P : ℝ) = R.q₀ := by
      show ((p.1.1.P : ℕ) : ℝ) = R.q₀
      exact_mod_cast hp
    unfold main_structure_spectral_character_approximation.good_norm_condition
    refine ⟨(h_suppm_lt_q_prime p).le, ?_, Or.inl (h_degree_bound_31 p)⟩
    have : ((R.L' p).P : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply closure_bound
      rw [h_prime_q_zero, h_log_eq_2, real_power_exp_log q_pos_4]
      calc Real.exp (tendsto_to_zero_transverse_tendsto.sc.n * Real.log R.q₀) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo)
          ≤ Real.exp (tendsto_to_zero_transverse_tendsto.sc.n * Real.log R.q₀) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log tendsto_to_zero_transverse_tendsto.sc.lo) := by
            gcongr; exact_mod_cast h_left_component 2
        _ ≤ Real.exp (Real.log tendsto_to_zero_transverse_tendsto.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = tendsto_to_zero_transverse_tendsto.q := Real.exp_log zero_character_bounded_denominator
    exact_mod_cast this.le

end spectral_character_approximation.sieve_support_properties
