module

public import Proofs.sieve_weighted_bounds
public import Proofs.large_param_existence_2
public import Proofs.flat_function_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.exponential_threshold_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ceil_log_squared_bounds {x : ℝ} (hx : 3 ≤ x) :
    1 ≤ ⌈x * Real.log x ^ 2⌉₊ / 2 ∧ (⌈x * Real.log x ^ 2⌉₊ : ℝ) ≤ x ^ 4 := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  have h_log_nonneg_26 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_height_bound_23 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have linear_le_tower : 1 ≤ Real.log x ^ 2 := one_le_pow₀ h_log_nonneg_26
  have hy : (1 : ℝ) < x * Real.log x ^ 2 := by nlinarith
  have h2 : 1 < ⌈x * Real.log x ^ 2⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hy)
  refine ⟨by omega, ?_⟩
  have hc := Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
  have hsq : Real.log x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) h_height_bound_23 2
  have h3 : x * Real.log x ^ 2 ≤ x ^ 3 := by
    calc x * Real.log x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left hsq hx0.le
      _ = x ^ 3 := by ring
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  have h4 : x ^ 4 = x * x ^ 3 := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx3)]

theorem z_fourth_power_exp_bound {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ 4 ≤ x ^ (4 * (a + 30)) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (4 : ℝ) ≤ 4 * (a + 30) by linarith)
  have e : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rwa [e] at h

theorem power_inequality_x_exponent {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ≤ x ^ (a + 30) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ) ≤ a + 30 by linarith)
  rwa [Real.rpow_one] at h

variable (E : main_structure_spectral_character_approximation L)

theorem sequence_E_positive (j : ℕ) : 0 < E.exponential_threshold_diophantine_approximation_main_10 j :=
  mul_pos E.g.beta_pos_x (Real.exp_pos _)

theorem sequence_E_monotone {i j : ℕ} (h : i ≤ j) : E.exponential_threshold_diophantine_approximation_main_10 i ≤ E.exponential_threshold_diophantine_approximation_main_10 j := by
  unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) E.g.beta_pos_x.le
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hij hN) E.g.h_eta_pos_4.le

theorem sequence_E_upper_bound {j : ℕ} {μ : ℝ} (h : μ ∈ E.union_of_sets_for_block j) : E.exponential_threshold_diophantine_approximation_main_10 j < μ := by
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at ht
  have hη := E.g.h_eta_pos_4
  have hβ := E.g.beta_pos_x
  obtain ⟨h1, -⟩ := hμ
  refine lt_of_le_of_lt ?_ h1
  unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
  have j_plus_one_le_t : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
  exact mul_le_mul_of_nonneg_right j_plus_one_le_t hη.le

end spectral_character_approximation.exponential_threshold_bounds

namespace spectral_character_approximation.energy_and_field_height_existence_thresholds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open spectral_character_approximation.exponential_threshold_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_existence_threshold_energy_and_field_height_existence_thresholds :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x → ∀ p : R.supp,
      1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 ∧ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ (R.L' p).Z ∧ 0 < ((R.L' p).A : ℝ) ∧
      ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.a₀) / (R.L' p).P ≤ (R.L' p).A ∧
      ∀ (k : R.irreducible_complex_representation_data) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j ≠ 0 →
        j + (R.L' p).m₁ < (R.L' p).alg_closure_zmod_p_unitary_approximation_setup ∧ (R.L' p).exponential_threshold_diophantine_approximation_main_10 (j + 1) ≤ 2 * tendsto_to_zero_transverse_tendsto.a₀ := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max x₁ 3, fun tendsto_to_zero_transverse_tendsto R hx p => ?_⟩
  have hx3 : (3 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) hx
  have hF := (hx₁ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) hx)).1
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have ha := R.a_nonneg
  obtain ⟨h_ceil_log_bound_2, integrality_iff_real_cast⟩ := ceil_log_squared_bounds hx3
  have h_ratio_bound_2 : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ 4 := integrality_iff_real_cast
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have hcard : 3 ≤ 10 * Fintype.card (L ≃ₐ[ℚ] L) := by
    have := Fintype.card_pos_iff.2 ⟨(1 : L ≃ₐ[ℚ] L)⟩
    omega
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ integral_valued_implies_bounded_denominator hcard
  have h_x_le_shift := z_fourth_power_exp_bound (by linarith : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x) ha
  have q0_cube_pos : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ integral_valued_implies_bounded_denominator
  have h_rpow_nonneg_6 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have h_quadratic_eq : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (h_ratio_bound_2.trans h_x_le_shift) (by positivity)
      _ = (R.q₀ : ℝ) ^ 3 * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right hq3 h_rpow_nonneg_6
      _ ≤ R.Z := R.z_upper_bound
  have term_awhyvo : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ R.Z := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) tendsto_to_zero_transverse_tendsto.log_sq_ceiling) (sub_nonneg.2 q0_cube_pos)]
  have h_z_nonneg : 0 < R.Z := by linarith [R.lower_bound_z]
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (pow_pos h_z_nonneg _) R.sieve_height_bound
  have a0_eq_product : tendsto_to_zero_transverse_tendsto.a₀ = tendsto_to_zero_transverse_tendsto.h * tendsto_to_zero_transverse_tendsto.x := rfl
  have ha₀ : 0 < tendsto_to_zero_transverse_tendsto.a₀ := by rw [a0_eq_product]; exact mul_pos hh hx0
  have zero_character_bounded_denominator : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := pow_pos (by linarith) 3
  have prime_factor_result : 0 < R.β := by rw [R.β_eq]; exact div_pos (mul_pos hh hx0) zero_character_bounded_denominator
  have h_indep_29 : (R.L' p).Z = R.Z := rfl
  have h_w_bound_3 : (R.L' p).g.β = R.β := R.beta_preserved p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
    rw [h_w_bound_3, h_indep_29, Real.coe_toNNReal _ (mul_pos prime_factor_result h_z_nonneg).le]
  refine ⟨h_ceil_log_bound_2, term_awhyvo, by rw [hA]; exact mul_pos prime_factor_result h_z_nonneg, ?_, ?_⟩
  · rw [hA]
    have hP : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by
      have h5 : 1 ≤ (R.L' p).P := le_trans (by norm_num) (R.L' p).lower_bound_on_M
      exact_mod_cast h5
    have hd : ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * 2 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by exact_mod_cast Nat.div_mul_le_self tendsto_to_zero_transverse_tendsto.log_sq_ceiling 2
    have hnum : 0 ≤ ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.a₀) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    calc ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.a₀) / (R.L' p).P ≤ ((tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2 : ℕ) : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.a₀) :=
          div_le_self hnum hP
      _ ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * tendsto_to_zero_transverse_tendsto.a₀ := by nlinarith
      _ ≤ R.β * R.Z := by
          rw [R.β_eq, a0_eq_product, div_mul_eq_mul_div, le_div_iff₀ zero_character_bounded_denominator]
          nlinarith [mul_le_mul_of_nonneg_left h_quadratic_eq (mul_pos hh hx0).le]
  · intro k τ j homogeneous_lift_valuation_coefficient_matrix_encoding
    have h_diophantine_result := hF p (R.index_to_component k)
    rcases ((R.L' p).union_of_sets_for_block j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
    · exact absurd (spectral_character_approximation.flat_function_bounds.flat_zero_on_empty (E := R.L' p) (a₀ := tendsto_to_zero_transverse_tendsto.a₀) (S := R.S) k τ j hj)
        homogeneous_lift_valuation_coefficient_matrix_encoding
    have boolean_component_weight : ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j : ℝ) ≤ R.S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)) :=
      spectral_character_approximation.flat_function_bounds.flat_bound_by_log h_diophantine_result ⟨k, rfl⟩ τ j hμ
    have h1 : (1 : ℝ) ≤ ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S k) τ j : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 homogeneous_lift_valuation_coefficient_matrix_encoding
    have hS : R.S k τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)) ≠ 0 := by
      intro h0
      rw [h0] at boolean_component_weight
      linarith
    have hsupp := (h_diophantine_result.supp ⟨k, rfl⟩ τ (Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)) hS).2
    have ideal_restriction_norm_bound := sequence_E_upper_bound (R.L' p) hμ
    have hμ0 : 0 < μ := lt_trans (sequence_E_positive (R.L' p) j) ideal_restriction_norm_bound
    have h_mu_bound_2 : tendsto_to_zero_transverse_tendsto.a₀ * Real.exp (-Real.log (tendsto_to_zero_transverse_tendsto.a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha₀ hμ0)]
      field_simp
    rw [h_mu_bound_2] at hsupp
    have term_llixxv : (R.L' p).m₁ ≤ (R.L' p).alg_closure_zmod_p_unitary_approximation_setup := (R.L' p).m1_le_closure
    have h_j_lt_w : j + (R.L' p).m₁ < (R.L' p).alg_closure_zmod_p_unitary_approximation_setup := by
      by_contra hc
      push_neg at hc
      have := sequence_E_monotone (R.L' p) (show (R.L' p).alg_closure_zmod_p_unitary_approximation_setup - (R.L' p).m₁ ≤ j by omega)
      linarith
    refine ⟨h_j_lt_w, (sequence_E_monotone (R.L' p) (show j + 1 ≤ (R.L' p).alg_closure_zmod_p_unitary_approximation_setup - (R.L' p).m₁ by omega)).trans ?_⟩
    have htop : R.β * Real.exp ((((R.L' p).alg_closure_zmod_p_unitary_approximation_setup : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) <
        tendsto_to_zero_transverse_tendsto.a₀ := R.exp_bound_x p.1 p.2
    have h_shifted_arg_fin : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((R.L' p).P : ℝ) :=
      (R.L' p).eta_decay_rate
    have hm1 : (R.L' p).m₁ = ⌈Real.log ((R.L' p).P : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)⌉₊ := R.m_one_def p.1 p.2
    have log_power_bound_3 : Real.log ((R.L' p).P : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [hm1]
      exact Nat.le_ceil _
    have h_root_subfield : 0 < Real.log ((R.L' p).P : ℝ) := by
      have h5 : 1 < (R.L' p).P := lt_of_lt_of_le (by norm_num) (R.L' p).lower_bound_on_M
      exact Real.log_pos (by exact_mod_cast h5)
    have hc0 : 0 ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η :=
      mul_nonneg (Nat.cast_nonneg _) (R.L' p).g.h_eta_pos_4.le
    have hX : 3 ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 30) := hx3.trans (power_inequality_x_exponent (by linarith) ha)
    have preservation : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = Real.log ((R.L' p).P : ℝ) := by
      rw [← h_shifted_arg_fin]
      ring
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)) ≤
        Real.log ((R.L' p).P : ℝ) :=
      (mul_le_mul_of_nonneg_left log_power_bound_3 hc0).trans preservation.le
    have c_le_x : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * tendsto_to_zero_transverse_tendsto.x ^ (a + 30) ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have h3 := mul_lt_mul_of_pos_left hcon h_root_subfield
      have h4 : Real.log ((R.L' p).P : ℝ) * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)) =
          ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * tendsto_to_zero_transverse_tendsto.x ^ (a + 30)) := by ring
      linarith
    have norm_inv_two_complex_le_one : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η ≤ Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, mul_nonneg hc0 (sub_nonneg.2 hX)]
    have h_exp_bound_9 : Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤ 2 :=
      (Real.exp_le_exp.2 norm_inv_two_complex_le_one).trans (Real.exp_log (by norm_num)).le
    have hsplit : (R.L' p).exponential_threshold_diophantine_approximation_main_10 ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup - (R.L' p).m₁) =
        R.β * Real.exp ((((R.L' p).alg_closure_zmod_p_unitary_approximation_setup : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) := by
      have e : (((R.L' p).alg_closure_zmod_p_unitary_approximation_setup : ℝ) - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η =
          (((R.L' p).alg_closure_zmod_p_unitary_approximation_setup : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η +
            (R.L' p).N₁ * (R.L' p).g.η := by ring
      unfold main_structure_spectral_character_approximation.exponential_threshold_diophantine_approximation_main_10
      rw [h_w_bound_3, Nat.cast_sub term_llixxv, e, Real.exp_add]
      ring
    rw [hsplit]
    calc R.β * Real.exp ((((R.L' p).alg_closure_zmod_p_unitary_approximation_setup : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤
          tendsto_to_zero_transverse_tendsto.a₀ * Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) :=
          mul_le_mul_of_nonneg_right htop.le (Real.exp_pos _).le
      _ ≤ tendsto_to_zero_transverse_tendsto.a₀ * 2 := mul_le_mul_of_nonneg_left h_exp_bound_9 ha₀.le
      _ = 2 * tendsto_to_zero_transverse_tendsto.a₀ := mul_comm _ _

end spectral_character_approximation.energy_and_field_height_existence_thresholds

end
