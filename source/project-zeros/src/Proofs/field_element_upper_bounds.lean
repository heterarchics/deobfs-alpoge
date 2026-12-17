module
public import Proofs.galois_field_construction_2
public import Proofs.galois_invariance_property

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc approximation_step_frobenius_approximation_convergence (q α) (S α).iterative_join}
  {p : place_type_measure_minkowski_constructions L} {s : σ → ℝ} {cS : ℕ}

theorem four_t40_bounds_and_card_log_bound (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L} (h_finset_property : NumberField.house (π : L) ≤ sc.T) (hW : w.supported_by_K_only ^ 10 ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      2 * (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (vec_mod_q w.D (ST.h * ST.D α))) ≤ ST.scale_params_2.T) ∧
      ∀ α (x : vec_mod_q w.D (ST.h * ST.D α)),
        (Fintype.card w.D : ℝ) * basis_repr_max_nat_abs (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (-(π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x)) ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have h_growth_bound_6 : 0 < sc.T ^ 40 := pow_pos valuation_subring_integral 40
  have sigma_zero_result : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr h_growth_bound_6.le
  have pow_pos_bound_2 : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ h_growth_bound_6.ne', one_mul]
  have hh : sc.T ^ 41 ≤ (ST.h : ℝ) := ST.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < ST.h := lt_of_lt_of_le (pow_pos valuation_subring_integral 41) hh
  have hb : field_good_constant (w.basis_poly_term approximation_step_frobenius_approximation_convergence) w.supported_by_K_only := w.entropy_admissible.galois_invariance_of_property approximation_step_frobenius_approximation_convergence
  have hc1 : 1 ≤ w.supported_by_K_only := hb.one_le
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := hb.card_le
  have h_c_sq_bound : w.supported_by_K_only ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hc1 (by norm_num)) hW
  have h_case : w.supported_by_K_only ≤ sc.T := le_trans (le_self_pow₀ hc1 (by norm_num)) h_c_sq_bound
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans hdc h_case
  have h_is_unit_diff : (Fintype.card w.D : ℝ) / ST.h ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ height_bound_with_discriminant_height_and_lattice_definitions]
    calc (Fintype.card w.D : ℝ) ≤ sc.T := hd
      _ = (sc.T ^ 40)⁻¹ * sc.T ^ 41 := pow_pos_bound_2.symm
      _ ≤ (sc.T ^ 40)⁻¹ * ST.h := mul_le_mul_of_nonneg_left hh sigma_zero_result
  have h3 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ analytic_approx
  have q_lam_sq_nonneg : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ analytic_approx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have pow_k_eq_16 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ analytic_approx (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) pow_k_eq_16
    linarith
  · linarith
  · rw [mul_div_assoc]; linarith
  · intro α
    have hcard : Fintype.card (vec_mod_q w.D (ST.h * ST.D α)) = (ST.h * ST.D α) ^ Fintype.card w.D := by
      simp [vec_mod_q, ZMod.card]
    rw [hcard, Nat.cast_pow, Real.log_pow, ST.t_eq_two_sc_t.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h3 hX) q_lam_sq_nonneg zero_le_one (by positivity)
        _ = sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.q_lower_bound_3 α
    have nonvanishing_log_representation : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    have hmul : (Fintype.card w.D : ℝ) * Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤
        (Fintype.card w.D : ℝ) * Real.log (q α) := mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)
    linarith [hq α]
  · intro α x
    have hneg : basis_repr_max_nat_abs (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (-(π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x)) = basis_repr_max_nat_abs (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x) := by
      simp only [basis_repr_max_nat_abs, map_neg, Finsupp.neg_apply, Int.natAbs_neg]
    rw [hneg]
    have hm := hb.field_height_mul_le_c3_house_height π (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x)
    have hiv : (basis_repr_max_nat_abs (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x) : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (field_repr_coeff_lt_q (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
    have hc3 : 0 ≤ w.supported_by_K_only ^ 3 := pow_nonneg hc0 3
    have cubic_nonneg : 0 ≤ w.supported_by_K_only ^ 3 * sc.T := mul_nonneg hc3 valuation_subring_integral.le
    have hA : w.supported_by_K_only ^ 3 * NumberField.house (π : L) * (basis_repr_max_nat_abs (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x) : ℝ) ≤
        w.supported_by_K_only ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_finset_property hc3) hiv (Nat.cast_nonneg _) cubic_nonneg
    have implies_chain_step : sc.T ≤ sc.T ^ 3 := le_self_pow₀ analytic_approx (by norm_num)
    have h2 : sc.T * sc.T ≤ 4 * sc.T ^ 3 * sc.T := by nlinarith
    calc (Fintype.card w.D : ℝ) * (basis_repr_max_nat_abs (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * (w.supported_by_K_only ^ 3 * NumberField.house (π : L) *
            (basis_repr_max_nat_abs (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ (Fintype.card w.D : ℝ) * (w.supported_by_K_only ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
      _ ≤ w.supported_by_K_only * (w.supported_by_K_only ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_right hdc (mul_nonneg cubic_nonneg hX)
      _ = w.supported_by_K_only ^ 4 * sc.T * ((ST.h : ℝ) * ST.D α) := by ring
      _ ≤ sc.T * sc.T * ((ST.h : ℝ) * ST.D α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_c_sq_bound valuation_subring_integral.le) hX
      _ ≤ 4 * sc.T ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) := mul_le_mul_of_nonneg_right h2 hX
      _ = 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) := by
          rw [show 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) =
            4 * sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, pow_pos_bound_2]
          ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := mul_le_mul_of_nonneg_left (ST.q_lower_bound_3 α) (by positivity)

end additive_combinatorics_sieve.Field.field_galois_approximation
