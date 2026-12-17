module

public import Proofs.sieve_weighted_bounds
public import Proofs.step_function_discretization
public import Proofs.sieve_support_bounds
public import Proofs.ring_hom_split_primes
public import Proofs.independence_sieve_construction
public import Proofs.sieve_norm_bounds
public import Proofs.norm_sq_log_bound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem full_sieve_construction.vanishing_and_norm_bounds :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      (R.construct_height_function X).step_mean = 0 ∧ (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle).step_mean = 0 ∧ (R.zmod_two X full_theorem_hypotheses_bundle).step_mean = 0 ∧
      (∀ v : R.supp → Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L, (∀ p b, (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (v p b)) →
        ∀ p : R.supp, (R.convolution_like_def p.1 p.2 (v p) X full_theorem_hypotheses_bundle).step_mean = 0) ∧
      norm_from_origin (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 ∧ norm_from_origin (R.zmod_two X full_theorem_hypotheses_bundle) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := sieve_support_properties.to_witness (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := sieve_support_properties.ite_equiv (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ threshold_n (le_of_max_le_left h_cubic_bound_9) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hx₂⟩ := hc₂ threshold_n (le_of_max_le_right h_cubic_bound_9) scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (3 * |B| + 1)) (by positivity))
  obtain ⟨x₄, integral_point_val⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * scalar_multiple_of_set_sequence *
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))| *
      |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| + 1)) (by positivity))
  refine ⟨max (max x₄ (16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))|))
    (max (max x₁ x₂) (max (max 3 x₃) (2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8)))))),
    fun tendsto_to_zero_transverse_tendsto R hx X full_theorem_hypotheses_bundle h_encard_le => ?_⟩
  have h_alpha_coord_eq := le_of_max_le_left hx
  replace hx := le_of_max_le_right hx
  have hxd : 2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8))) ≤ tendsto_to_zero_transverse_tendsto.x :=
    le_trans (le_max_right _ _) (le_of_max_le_right hx)
  replace hx : max (max x₁ x₂) (max 3 x₃) ≤ tendsto_to_zero_transverse_tendsto.x :=
    max_le (le_of_max_le_left hx) (le_trans (le_max_left _ _) (le_of_max_le_right hx))
  have hx3 : (3 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) (le_of_max_le_right hx)
  have h_x3_le_x_2 : x₃ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_right _ _) (le_of_max_le_right hx)
  have hT := hx₁ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_left _ _) (le_of_max_le_left hx))
  have hS := hx₂ tendsto_to_zero_transverse_tendsto R (le_trans (le_max_right _ _) (le_of_max_le_left hx))
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have nonvanishing_log_representation : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg hx1
  have h_height_bound_23 : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have integrality_iff_real_cast : tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 := by
    have : Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := pow_le_pow_left₀ nonvanishing_log_representation h_height_bound_23 2
    nlinarith
  have h1 : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling := by
    show 1 ≤ ⌈tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2⌉₊
    have hl : 0 < Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_pos (by linarith)
    exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have h2 : tendsto_to_zero_transverse_tendsto.log_sq_ceiling ≤ R.sc'.n := by
    rw [R.n'_eq]
    apply Nat.ceil_mono
    have zero_character_bounded_denominator : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.q0_prime.one_lt.le)
    have hxp : tendsto_to_zero_transverse_tendsto.x ^ (3 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.a_nonneg])
    have h3 : tendsto_to_zero_transverse_tendsto.x ^ (3 : ℝ) = tendsto_to_zero_transverse_tendsto.x ^ 3 := by exact_mod_cast Real.rpow_natCast tendsto_to_zero_transverse_tendsto.x 3
    have hpos : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_nonneg (by linarith) _
    calc tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 := integrality_iff_real_cast
      _ = tendsto_to_zero_transverse_tendsto.x ^ (3 : ℝ) := h3.symm
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := hxp
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := le_mul_of_one_le_left hpos zero_character_bounded_denominator
      _ ≤ R.Z := R.z_upper_bound
  have hlo : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.lo := by
    have jac_det_field : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.lower_bound_z
    have hh : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.h := le_trans (one_le_pow₀ jac_det_field) R.sieve_height_bound
    have analytic_approx : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.T := le_trans (by norm_num) tendsto_to_zero_transverse_tendsto.sc.sc_T_lower_bound
    exact le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hh analytic_approx)) tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.lower_endpoint_bound
  have approximation_bound_4 : (R.q' : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := by
    have hc : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n := by simp [full_sieve_construction.q']
    have q_ne_zero_6 : (0 : ℝ) ≤ R.q' := Nat.cast_nonneg _
    have h_witness_37 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := one_le_pow₀ hlo
    calc (R.q' : ℝ) ≤ R.q' * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := le_mul_of_one_le_right q_ne_zero_6 h_witness_37
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := by rw [hc]
      _ ≤ tendsto_to_zero_transverse_tendsto.q := R.q_bound
  have jac_det_field : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.lower_bound_z
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.t_eq_z_pow]
    rcases Nat.eq_zero_or_pos scalar_multiple_of_set_sequence with h0 | h0
    · subst h0
      have := R.sc'.sc_T_lower_bound
      rw [R.t_eq_z_pow, pow_zero] at this
      norm_num at this
    · exact le_self_pow₀ jac_det_field h0.ne'
  have h_d_exists : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) ≤ R.Z := by
    have hd : Fintype.card tendsto_to_zero_transverse_tendsto.w.D = Fintype.card (L ≃ₐ[ℚ] L) := independent_set_frobenius_density.discriminator_card_equals_galois tendsto_to_zero_transverse_tendsto.w.tomasking_structure
    rw [hd]
    set d := Fintype.card (L ≃ₐ[ℚ] L)
    have modular_difference_expression_derivative : (d : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * d) := by
      have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
      have norm_inv_two_rat_le_one : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.two_le
      calc (d : ℝ) ≤ (2 : ℝ) ^ d := h2
        _ ≤ (2 : ℝ) ^ (10 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (R.q₀ : ℝ) ^ (10 * d) := pow_le_pow_left₀ (by norm_num) norm_inv_two_rat_le_one _
    have hx2 : 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
      have hxp : tendsto_to_zero_transverse_tendsto.x ^ (3 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.a_nonneg])
      have h3 : tendsto_to_zero_transverse_tendsto.x ^ (3 : ℝ) = tendsto_to_zero_transverse_tendsto.x ^ 3 := by exact_mod_cast Real.rpow_natCast tendsto_to_zero_transverse_tendsto.x 3
      have h23 : 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 := by nlinarith
      calc 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 3 := h23
        _ = tendsto_to_zero_transverse_tendsto.x ^ (3 : ℝ) := h3.symm
        _ ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := hxp
    calc (d : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) ≤ (R.q₀ : ℝ) ^ (10 * d) * tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) :=
          mul_le_mul modular_difference_expression_derivative hx2 (by positivity) (by positivity)
      _ ≤ R.Z := R.z_upper_bound
  have hlq : Real.log tendsto_to_zero_transverse_tendsto.q ≤ 2 * tendsto_to_zero_transverse_tendsto.x ^ 2 := tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds
  have hA2 : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.q ≤ R.sc'.T := by
    have : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.q ≤ (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) :=
      mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
    linarith
  have hA' : ∀ p : R.supp, is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.log_sq_ceiling R.q' := by
    intro p
    refine ⟨?_, ?_⟩
    · have hSd := (hS.1 p).2.1.1
      have one_le_upsilon_2 : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have linear_le_tower : R.sc'.lo ^ 2 ≤ ((R.L' p).Υ : ℝ) := by
        have := (R.pl p.1 p.2).sc_lo_sq_bound
        simpa [main_structure_spectral_character_approximation.Υ, full_sieve_construction.L', full_sieve_construction.depends_on, prime_ideal_sieve_data.prime_ideal_sieve_data_enriched] using this
      have h_log_ratio : (1 : ℝ) ≤ R.sc'.lo := by rw [R.h_lo_eq]; exact hlo
      have lo_le_upsilon : R.sc'.lo ≤ ((R.L' p).Υ : ℝ) ^ 2 := by nlinarith
      rcases le_or_gt 0 (R.sc'.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling) with hY | hY
      · exact le_trans (mul_le_mul_of_nonneg_left lo_le_upsilon hY) hSd
      · have : R.sc'.Y ^ tendsto_to_zero_transverse_tendsto.log_sq_ceiling * R.sc'.lo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by linarith)
        exact le_trans this (Nat.cast_nonneg _)
    · have hpos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have : Real.log R.q' ≤ Real.log tendsto_to_zero_transverse_tendsto.q := Real.log_le_log hpos approximation_bound_4
      have : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * Real.log tendsto_to_zero_transverse_tendsto.q :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      linarith
  have hA : is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q := by
    refine ⟨?_, hA2⟩
    rw [R.Y'_eq, R.h_lo_eq]
    set m := tendsto_to_zero_transverse_tendsto.log_sq_ceiling
    set Y := tendsto_to_zero_transverse_tendsto.sc.Y
    set lo := tendsto_to_zero_transverse_tendsto.sc.lo
    have zero_character_bounded_denominator : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := Nat.cast_nonneg _
    have h_one_le_lo_cubed : lo ^ 3 ≤ tendsto_to_zero_transverse_tendsto.q := by
      have h_coeff_eq_5 : (1 : ℝ) ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.prime_q.one_lt.le))
          (one_le_pow₀ (by exact_mod_cast R.q0_prime.one_lt.le))
      have h_last_bound_3 : 0 ≤ lo ^ 3 := by positivity
      calc lo ^ 3 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * lo ^ 3 := le_mul_of_one_le_left h_last_bound_3 h_coeff_eq_5
        _ ≤ tendsto_to_zero_transverse_tendsto.q := R.q_bound
    have v_le_bound_expr : 3 * B * Real.log tendsto_to_zero_transverse_tendsto.x ^ 3 ≤ tendsto_to_zero_transverse_tendsto.x := by
      have h := hx₃ tendsto_to_zero_transverse_tendsto.x h_x3_le_x_2
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x ^ 3 by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x by linarith)] at h
      have hB : 3 * B ≤ 3 * |B| := by linarith [le_abs_self B]
      have h_witness_37 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x ^ 3 := by positivity
      have hc : 3 * |B| * (1 / (3 * |B| + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 3 * B * Real.log tendsto_to_zero_transverse_tendsto.x ^ 3 ≤ 3 * |B| * Real.log tendsto_to_zero_transverse_tendsto.x ^ 3 := mul_le_mul_of_nonneg_right hB h_witness_37
        _ ≤ 3 * |B| * (1 / (3 * |B| + 1) * tendsto_to_zero_transverse_tendsto.x) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = (3 * |B| * (1 / (3 * |B| + 1))) * tendsto_to_zero_transverse_tendsto.x := by ring
        _ ≤ 1 * tendsto_to_zero_transverse_tendsto.x := mul_le_mul_of_nonneg_right hc (by linarith)
        _ = tendsto_to_zero_transverse_tendsto.x := one_mul _
    have l_ne_one : 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hm : (m : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 by positivity)
      have : 1 ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by nlinarith
      show ((⌈tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have h_log_inverse_eq : tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ Real.log tendsto_to_zero_transverse_tendsto.q := tendsto_to_zero_transverse_tendsto.x_sq_log_bound
    have exp_nilpotent_intertiner : 3 * (m : ℝ) * Real.log |Y| ≤ 2 * Real.log tendsto_to_zero_transverse_tendsto.q := by
      rw [Real.log_abs]
      have hY := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.log_y_bound_4
      rcases le_or_gt B 0 with hB | hB
      · have : Real.log Y ≤ 0 := le_trans hY (mul_nonpos_of_nonpos_of_nonneg hB nonvanishing_log_representation)
        have : 3 * (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
        nlinarith
      · calc 3 * (m : ℝ) * Real.log Y ≤ 3 * (m : ℝ) * (B * Real.log tendsto_to_zero_transverse_tendsto.x) :=
              mul_le_mul_of_nonneg_left hY (by positivity)
          _ ≤ 3 * (2 * tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2) * (B * Real.log tendsto_to_zero_transverse_tendsto.x) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * tendsto_to_zero_transverse_tendsto.x * (3 * B * Real.log tendsto_to_zero_transverse_tendsto.x ^ 3) := by ring
          _ ≤ 2 * tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x := mul_le_mul_of_nonneg_left v_le_bound_expr (by positivity)
          _ ≤ 2 * Real.log tendsto_to_zero_transverse_tendsto.q := by nlinarith
    rcases le_or_gt (Y ^ m * lo) 0 with hneg | hpos
    · exact le_trans hneg zero_character_bounded_denominator
    · have log_height_nonneg : Y ≠ 0 := by
        rintro h0
        rw [h0, zero_pow (by omega), zero_mul] at hpos
        exact lt_irrefl _ hpos
      have h_decomp_14 : |Y| ^ (3 * m) ≤ (tendsto_to_zero_transverse_tendsto.q : ℝ) ^ 2 := by
        have pos_power_term : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.q := by
          have : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.q := by
            have := Real.add_one_le_exp (Real.log tendsto_to_zero_transverse_tendsto.q)
            have integral_valued_implies_bounded_denominator : (0 : ℝ) < Real.log tendsto_to_zero_transverse_tendsto.q := by nlinarith
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by simp [h] at integral_valued_implies_bounded_denominator)
          linarith
        rw [← Real.exp_log (pow_pos (abs_pos.2 log_height_nonneg) _), ← Real.exp_log (pow_pos pos_power_term 2)]
        apply Real.exp_le_exp.2
        rw [Real.log_pow, Real.log_pow]
        push_cast
        linarith
      have h_poly_ineq_5 : (Y ^ m * lo) ^ 3 ≤ (tendsto_to_zero_transverse_tendsto.q : ℝ) ^ 3 := by
        have h_coeff_eq_5 : (Y ^ m) ^ 3 ≤ |Y| ^ (3 * m) := by
          rw [← pow_mul, mul_comm m 3]
          exact le_trans (le_abs_self _) (by rw [abs_pow])
        have h_lo_nonneg_2 : 0 ≤ lo := by linarith
        calc (Y ^ m * lo) ^ 3 = (Y ^ m) ^ 3 * lo ^ 3 := by ring
          _ ≤ |Y| ^ (3 * m) * lo ^ 3 := mul_le_mul_of_nonneg_right h_coeff_eq_5 (by positivity)
          _ ≤ (tendsto_to_zero_transverse_tendsto.q : ℝ) ^ 2 * tendsto_to_zero_transverse_tendsto.q := mul_le_mul h_decomp_14 h_one_le_lo_cubed (by positivity) (by positivity)
          _ = (tendsto_to_zero_transverse_tendsto.q : ℝ) ^ 3 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num) zero_character_bounded_denominator h_poly_ineq_5
  have zmod_two_2 : norm_from_origin (R.zmod_two X full_theorem_hypotheses_bundle) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 := by
    have hQq : (Q : ℝ) ^ R.r' ≤ tendsto_to_zero_transverse_tendsto.q := by
      have h_coeff_eq_5 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.q0_prime.one_lt.le)) (one_le_pow₀ hlo)
      have h_log_height_nonneg_2 : (0 : ℝ) ≤ (Q : ℝ) ^ R.r' := by positivity
      calc (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3) := le_mul_of_one_le_right h_log_height_nonneg_2 h_coeff_eq_5
        _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.sc.lo ^ 3 := by ring
        _ ≤ tendsto_to_zero_transverse_tendsto.q := R.q_bound
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have transition_matrix_existence : 0 ≤ k := by have := R.a_nonneg; positivity
    have hpc := R.degree_monotone_circuit_complexity_encoding transition_matrix_existence hx1 R.q_le_two_x
    have hN : (tendsto_to_zero_transverse_tendsto.N : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := full_sieve_construction.N_leq_I_times_x
    have hP : (Fintype.card R.irreducible_complex_representation_data : ℝ) = tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index := by
      rw [show Fintype.card R.irreducible_complex_representation_data = tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index by simp [full_sieve_construction.irreducible_complex_representation_data]]; push_cast; ring
    have hd : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast independent_set_frobenius_density.discriminator_card_equals_galois tendsto_to_zero_transverse_tendsto.w.tomasking_structure
    have hI : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := by exact_mod_cast R.I_pos
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)
    have moller_character_formula : 0 ≤ d := Nat.cast_nonneg _
    have hsum : (tendsto_to_zero_transverse_tendsto.I : ℝ) + Fintype.card R.irreducible_complex_representation_data ≤ tendsto_to_zero_transverse_tendsto.I * ((6 + 2 * k) * tendsto_to_zero_transverse_tendsto.x) := by
      rw [hP]
      have : (tendsto_to_zero_transverse_tendsto.I : ℝ) * R.chain_module_at_index ≤ tendsto_to_zero_transverse_tendsto.I * (2 * k * tendsto_to_zero_transverse_tendsto.x + 4) := mul_le_mul_of_nonneg_left hpc (by linarith)
      linarith [mul_le_mul_of_nonneg_left hx1 (show (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I by linarith)]
    have h_log_pos_6 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.q := le_trans (by positivity) tendsto_to_zero_transverse_tendsto.x_sq_log_bound
    calc norm_from_origin (R.zmod_two X full_theorem_hypotheses_bundle) ^ 2 ≤ ((tendsto_to_zero_transverse_tendsto.I : ℝ) + Fintype.card R.irreducible_complex_representation_data) * Fintype.card tendsto_to_zero_transverse_tendsto.w.D * Real.log tendsto_to_zero_transverse_tendsto.q :=
          R.norm_squared_log_bound h_encard_le hQq
      _ ≤ (tendsto_to_zero_transverse_tendsto.I * ((6 + 2 * k) * tendsto_to_zero_transverse_tendsto.x)) * d * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) := by
          rw [hd]
          apply mul_le_mul (mul_le_mul_of_nonneg_right hsum moller_character_formula) hlq h_log_pos_6 (by positivity)
      _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 3 * (2 * d * (6 + 2 * k)) := by ring
      _ ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 3 * tendsto_to_zero_transverse_tendsto.x := mul_le_mul_of_nonneg_left hxd (by positivity)
      _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 := by ring
  refine ⟨R.eq_zero_independence_sieve_construction_4 h_encard_le hT hA, R.eq_zero_independence_sieve_construction_2 h_encard_le, R.eq_zero_independence_sieve_construction_3 h_encard_le,
    fun v boolean_component_weight p => R.eq_zero_independence_sieve_construction_5 h_encard_le h1 h2 (hA' p) p (v p) (boolean_component_weight p), ?_, ?_⟩
  · have h_x_le_shift : x₄ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_max_left _ _) h_alpha_coord_eq
    have h_lower_bound_43 : 16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| ≤ tendsto_to_zero_transverse_tendsto.x :=
      le_trans (le_max_right _ _) h_alpha_coord_eq
    have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
    have hI : (0 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I := Nat.cast_nonneg _
    have h_z_nonneg : (0 : ℝ) < R.Z := by linarith [R.lower_bound_z]
    have h_log_bound_166 : Real.log R.Z ≤
        40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log tendsto_to_zero_transverse_tendsto.x := by
      have := Real.log_le_log h_z_nonneg R.Z_O_i_le_S
      rwa [Real.log_rpow hx0] at this
    have hY := R.norm_sq_log_bound_family h_encard_le hT hA
    have h_analytic_4 := R.norm_sq_card_log_bound h_encard_le
    have h_finrank_pos : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast independent_set_frobenius_density.discriminator_card_equals_galois tendsto_to_zero_transverse_tendsto.w.tomasking_structure
    rw [h_finrank_pos] at h_analytic_4
    have ha0 := R.a_nonneg
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have transition_matrix_existence : 0 ≤ k := by positivity
    have hpc := R.degree_monotone_circuit_complexity_encoding transition_matrix_existence hx1 R.q_le_two_x
    have hN : (tendsto_to_zero_transverse_tendsto.N : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x := full_sieve_construction.N_leq_I_times_x
    have hP : (Fintype.card R.irreducible_complex_representation_data : ℝ) = tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index := by
      rw [show Fintype.card R.irreducible_complex_representation_data = tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index by simp [full_sieve_construction.irreducible_complex_representation_data]]; push_cast; ring
    have h_subset_span : (Fintype.card R.irreducible_complex_representation_data : ℝ) ≤ tendsto_to_zero_transverse_tendsto.I * ((6 + 2 * k) * tendsto_to_zero_transverse_tendsto.x) := by
      rw [hP]
      have : (tendsto_to_zero_transverse_tendsto.I : ℝ) * R.chain_module_at_index ≤ tendsto_to_zero_transverse_tendsto.I * (2 * k * tendsto_to_zero_transverse_tendsto.x + 4) := mul_le_mul_of_nonneg_left hpc hI
      linarith [mul_le_mul_of_nonneg_left hx1 hI]
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with h_diff_def
    have moller_column_decomposition : (1 : ℝ) ≤ d := by rw [h_diff_def]; exact_mod_cast Fintype.card_pos
    set M := 40 * d * ((a + 12) * cH + 11 * (a + 31)) with hM
    have moller_character_formula : (0 : ℝ) ≤ d := by linarith
    have omega1_relation : 0 ≤ M := by rw [hM]; positivity
    set floor_interval_norm_bounds := 6 + 2 * k with power_bound_9
    have h_galois_bound : 0 ≤ floor_interval_norm_bounds := by linarith
    rw [abs_of_nonneg h_galois_bound] at h_lower_bound_43
    have l_ne_one : 1 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have integrality_iff_real_cast : (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) ≤ 2 * tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 by positivity)
      have : 1 ≤ tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2 := one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ l_ne_one)
      show ((⌈tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have h_log_abs_norm : Real.log R.sc'.T ≤ scalar_multiple_of_set_sequence * M * Real.log tendsto_to_zero_transverse_tendsto.x := by
      rw [R.t_eq_z_pow, Real.log_pow]
      calc (scalar_multiple_of_set_sequence : ℝ) * Real.log R.Z ≤ scalar_multiple_of_set_sequence * (M * Real.log tendsto_to_zero_transverse_tendsto.x) := mul_le_mul_of_nonneg_left h_log_bound_166 (Nat.cast_nonneg _)
        _ = _ := by ring
    have c_pos : 0 < 32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1 := by
      have : 0 ≤ 32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) omega1_relation) h_galois_bound
      linarith
    have valuation_bound_6 : (32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * Real.log tendsto_to_zero_transverse_tendsto.x ^ 3 ≤ tendsto_to_zero_transverse_tendsto.x := by
      have h := integral_point_val tendsto_to_zero_transverse_tendsto.x h_x_le_shift
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x ^ 3 by positivity), abs_of_nonneg hx0.le, abs_of_nonneg omega1_relation,
        abs_of_nonneg h_galois_bound] at h
      have h' : Real.log tendsto_to_zero_transverse_tendsto.x ^ 3 ≤ 1 / (32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * tendsto_to_zero_transverse_tendsto.x := h
      calc (32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * Real.log tendsto_to_zero_transverse_tendsto.x ^ 3
          ≤ (32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * (1 / (32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * tendsto_to_zero_transverse_tendsto.x) :=
            mul_le_mul_of_nonneg_left h' c_pos.le
        _ = tendsto_to_zero_transverse_tendsto.x := by rw [← mul_assoc, mul_one_div_cancel c_pos.ne', one_mul]
    have h_lt_ne_zero : 0 ≤ Real.log R.sc'.T := Real.log_nonneg R.T_at_least_one_independence_sieve_construction
    have hu : 16 * floor_interval_norm_bounds * (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.sc'.T) ≤ tendsto_to_zero_transverse_tendsto.x ^ 2 := by
      have e1 : d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.sc'.T ≤ d * (2 * tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 2) * (scalar_multiple_of_set_sequence * M * Real.log tendsto_to_zero_transverse_tendsto.x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left integrality_iff_real_cast (by linarith)) h_log_abs_norm h_lt_ne_zero
          (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hx0.le) (sq_nonneg _)))
      have h_poly_coeff_nonneg : 0 ≤ 2 * d * scalar_multiple_of_set_sequence * M * tendsto_to_zero_transverse_tendsto.x :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg _)) omega1_relation) hx0.le
      have eval_rename_sum_inr_eq_aeval_map : (32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.sc'.T) ≤ 2 * d * scalar_multiple_of_set_sequence * M * tendsto_to_zero_transverse_tendsto.x ^ 2 := by
        calc (32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.sc'.T)
            ≤ (32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * (2 * d * scalar_multiple_of_set_sequence * M * tendsto_to_zero_transverse_tendsto.x * Real.log tendsto_to_zero_transverse_tendsto.x ^ 3) :=
              mul_le_mul_of_nonneg_left (e1.trans_eq (by ring)) c_pos.le
          _ = 2 * d * scalar_multiple_of_set_sequence * M * tendsto_to_zero_transverse_tendsto.x * ((32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * Real.log tendsto_to_zero_transverse_tendsto.x ^ 3) := by ring
          _ ≤ 2 * d * scalar_multiple_of_set_sequence * M * tendsto_to_zero_transverse_tendsto.x * tendsto_to_zero_transverse_tendsto.x := mul_le_mul_of_nonneg_left valuation_bound_6 h_poly_coeff_nonneg
          _ = _ := by ring
      have bounded_rational_projection_from_linear_map : (32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * (16 * floor_interval_norm_bounds * (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.sc'.T)) ≤
          (32 * d * scalar_multiple_of_set_sequence * M * floor_interval_norm_bounds + 1) * tendsto_to_zero_transverse_tendsto.x ^ 2 := by
        have := mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map (show 0 ≤ 16 * floor_interval_norm_bounds by linarith)
        linarith [sq_nonneg tendsto_to_zero_transverse_tendsto.x]
      exact le_of_mul_le_mul_left bounded_rational_projection_from_linear_map c_pos
    have pow_k_eq_16 : 16 * floor_interval_norm_bounds ≤ tendsto_to_zero_transverse_tendsto.x := by linarith [mul_nonneg (sub_nonneg.2 moller_column_decomposition) h_galois_bound]
    have h_sq_le_fourth : tendsto_to_zero_transverse_tendsto.x ^ 2 ≤ tendsto_to_zero_transverse_tendsto.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have h_reduce_poly : tendsto_to_zero_transverse_tendsto.x ^ 3 ≤ tendsto_to_zero_transverse_tendsto.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have norm_bound_ineq_2 : floor_interval_norm_bounds * tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x ^ 4 / 16 := by linarith [mul_le_mul_of_nonneg_right pow_k_eq_16 hx0.le]
    have h_card_sum_bound_2 : norm_from_origin (R.construct_height_function X) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 / 8 := by
      calc norm_from_origin (R.construct_height_function X) ^ 2 ≤ Fintype.card R.irreducible_complex_representation_data * (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.sc'.T + 1) := hY
        _ ≤ (tendsto_to_zero_transverse_tendsto.I * (floor_interval_norm_bounds * tendsto_to_zero_transverse_tendsto.x)) * (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.sc'.T + 1) :=
            mul_le_mul_of_nonneg_right h_subset_span
              (add_nonneg (mul_nonneg (mul_nonneg moller_character_formula (Nat.cast_nonneg _)) h_lt_ne_zero) zero_le_one)
        _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x * (floor_interval_norm_bounds * (d * tendsto_to_zero_transverse_tendsto.log_sq_ceiling * Real.log R.sc'.T)) + tendsto_to_zero_transverse_tendsto.I * (floor_interval_norm_bounds * tendsto_to_zero_transverse_tendsto.x) := by ring
        _ ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x * (tendsto_to_zero_transverse_tendsto.x ^ 2 / 16) + tendsto_to_zero_transverse_tendsto.I * (tendsto_to_zero_transverse_tendsto.x ^ 4 / 16) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI hx0.le)
            · exact mul_le_mul_of_nonneg_left norm_bound_ineq_2 hI
        _ ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 / 8 := by linarith [mul_le_mul_of_nonneg_left h_reduce_poly hI]
    have h_log_pos_6 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.q := le_trans (by positivity) tendsto_to_zero_transverse_tendsto.x_sq_log_bound
    have h_remaining_10 : norm_from_origin (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ^ 2 ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 / 8 := by
      calc norm_from_origin (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ^ 2 ≤ Fintype.card R.irreducible_complex_representation_data * d * Real.log tendsto_to_zero_transverse_tendsto.q := h_analytic_4
        _ ≤ (tendsto_to_zero_transverse_tendsto.I * (floor_interval_norm_bounds * tendsto_to_zero_transverse_tendsto.x)) * d * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_subset_span (by linarith)) hlq h_log_pos_6
            (mul_nonneg (mul_nonneg hI (mul_nonneg h_galois_bound hx0.le)) (by linarith))
        _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 3 * (2 * d * floor_interval_norm_bounds) := by ring
        _ ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 3 * (tendsto_to_zero_transverse_tendsto.x / 8) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI (pow_nonneg hx0.le 3))
        _ = tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 / 8 := by ring
    calc norm_from_origin (R.construct_height_function X ⊞₂ R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ^ 2 ≤ (norm_from_origin (R.construct_height_function X) + norm_from_origin (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (spectral_character_approximation.prime_weight_entropy_bounds.norm_subadditive_norm_group_action_properties _ _) 2
      _ ≤ 2 * (norm_from_origin (R.construct_height_function X) ^ 2 + norm_from_origin (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ^ 2) := by
          linarith [sq_nonneg (norm_from_origin (R.construct_height_function X) - norm_from_origin (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle))]
      _ ≤ tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.x ^ 4 := by linarith [h_card_sum_bound_2, h_remaining_10, mul_nonneg hI (pow_nonneg hx0.le 4)]
  · exact zmod_two_2

end spectral_character_approximation
