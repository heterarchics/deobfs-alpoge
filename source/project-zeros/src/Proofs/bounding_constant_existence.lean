module

public import Proofs.crt_measure_norm_bounds
public import Proofs.repr_coefficient_house_bound

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.bounding_constant_existence
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc approximation_step_frobenius_approximation_convergence (q α) (S α).iterative_join}
  {p : place_type_measure_minkowski_constructions L} {s : σ → ℝ} {cS : ℕ}

theorem existence_of_bounding_constant_bounding_constant_existence (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS) {π : 𝓞 L}
    (h_finset_property : NumberField.house (π : L) ≤ sc.T) (hW : w.supported_by_K_only ^ 10 ≤ sc.T) (α : σ) :
    ∃ B : ℕ, (∀ x : vec_mod_q w.D (ST.D α * ST.h ^ 2), basis_repr_max_nat_abs (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x) ≤ B) ∧
      (Fintype.card w.D : ℝ) * (2 * (B : ℝ) / ST.exponent_bound α + (ST.exponent_bound α : ℝ) / q α) ≤ 4 * (sc.T ^ 40)⁻¹ := by
  set Q : ℝ := ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) with hQ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  set T : ℝ := sc.T with hT
  set U : ℝ := (ST.exponent_bound α : ℝ) with submatrix_def
  set qq : ℝ := (q α : ℝ) with h_eq_q
  set c : ℝ := w.supported_by_K_only with hc
  set X : ℝ := c * T * c * d * Q with hX
  have h_support_ge_100_2 : 100 ≤ c := w.entropy_admissible.hundred
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hdc : d ≤ c := w.entropy_admissible.norm_le_total_norm
  have moller_character_formula : 0 ≤ d := Nat.cast_nonneg _
  have c1_nonneg : c ≤ c ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have h_c_sq_bound : c ^ 4 ≤ c ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_case : c ≤ T := c1_nonneg.trans hW
  have analytic_approx : 1 ≤ T := hc1.trans h_case
  have valuation_subring_integral : 0 < T := by linarith
  have h_q_plus_one_bound : 1 ≤ Q := by
    rw [hQ]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h_bound_56 : 0 ≤ U := Nat.cast_nonneg _
  have qq_pos : 0 < qq := by rw [h_eq_q]; exact_mod_cast NeZero.pos (q α)
  have h_growth_bound_6 : 0 < T ^ 40 := pow_pos valuation_subring_integral 40
  have h_t_pow_le_u : 4 * T ^ 43 * Q ≤ U := by
    have h1 : 4 * T ^ 3 * Q ≤ (T ^ 40)⁻¹ * U :=
      (ST.h_sieve_bound_3 α).trans (mul_le_mul_of_nonneg_right ST.τ''.2.2.2 h_bound_56)
    have h2 := mul_le_mul_of_nonneg_right h1 h_growth_bound_6.le
    have h3 : (T ^ 40)⁻¹ * U * T ^ 40 = U := by field_simp
    calc 4 * T ^ 43 * Q = 4 * T ^ 3 * Q * T ^ 40 := by ring
      _ ≤ U := by rw [← h3]; exact h2
  have h_power_le_qq : U * T ^ 41 ≤ qq := ST.h_pow_bound_39 α
  have h_log_height_nonneg_4 : 0 ≤ X := by positivity
  refine ⟨⌈X⌉₊, fun x => ?_, ?_⟩
  ·
    have h_house_bound_12 := w.house_bound_by_card_times_q approximation_step_frobenius_approximation_convergence x
    have h_coeff_bound_2 : NumberField.house (((π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x : 𝓞 L)) : L) ≤ T * (c * d * Q) := by
      have hm : (((π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x : 𝓞 L)) : L) = (π : L) * ((lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x : 𝓞 L) : L) := rfl
      rw [hm]
      refine (NumberField.house_mul_le _ _).trans ?_
      exact mul_le_mul h_finset_property h_house_bound_12 (NumberField.house_nonneg _) valuation_subring_integral.le
    unfold basis_repr_max_nat_abs
    refine Finset.sup_le fun j _ => ?_
    have hj := (w.entropy_admissible.house approximation_step_frobenius_approximation_convergence (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x)).1 j
    have hle : ((((w.basis_poly_term approximation_step_frobenius_approximation_convergence).repr (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x) j).natAbs : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      calc (|(((w.basis_poly_term approximation_step_frobenius_approximation_convergence).repr (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x) j : ℤ) : ℝ)|)
          ≤ c * NumberField.house (((π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) x : 𝓞 L)) : L) := by exact_mod_cast hj
        _ ≤ c * (T * (c * d * Q)) := mul_le_mul_of_nonneg_left h_coeff_bound_2 hc0
        _ = X := by rw [hX]; ring
    exact_mod_cast (hle.trans (Nat.le_ceil X))
  · have hB : ((⌈X⌉₊ : ℕ) : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one h_log_height_nonneg_4).le
    have u_pos_at_places : 0 < U := by nlinarith [pow_pos valuation_subring_integral 43]
    have hA : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ U := by
      have h_max_bound_4 : X ≤ c ^ 3 * T * Q := by
        rw [hX]
        have : c * T * c * d * Q = (c * c * d) * (T * Q) := by ring
        rw [this]
        have : c ^ 3 * T * Q = (c * c * c) * (T * Q) := by ring
        rw [this]
        have a_mem_q : 0 ≤ T * Q := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdc (by positivity)) a_mem_q
      have h_c4_le_t : c ^ 4 ≤ T := h_c_sq_bound.trans hW
      have e1 : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ)) * T ^ 40 ≤ c * (2 * (X + 1)) * T ^ 40 := by
        have := mul_le_mul hdc (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 2)) (by positivity) hc0
        exact mul_le_mul_of_nonneg_right this h_growth_bound_6.le
      have e2 : c * (2 * (X + 1)) * T ^ 40 ≤ 2 * c ^ 4 * T ^ 41 * Q + 2 * c * T ^ 40 := by
        have : c * (2 * (X + 1)) * T ^ 40 = 2 * c * X * T ^ 40 + 2 * c * T ^ 40 := by ring
        rw [this]
        have h' : 2 * c * X * T ^ 40 ≤ 2 * c * (c ^ 3 * T * Q) * T ^ 40 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_max_bound_4 (by positivity)) h_growth_bound_6.le
        have : 2 * c * (c ^ 3 * T * Q) * T ^ 40 = 2 * c ^ 4 * T ^ 41 * Q := by ring
        linarith
      have eval_rename_sum_inr_eq_aeval_map : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T ^ 43 * Q := by
        have pow_le_pow_11 : T ^ 42 ≤ T ^ 43 := pow_le_pow_right₀ analytic_approx (by norm_num)
        have h1 : 2 * c ^ 4 * T ^ 41 * Q ≤ 2 * T * T ^ 41 * Q := by
          have := mul_le_mul_of_nonneg_right h_c4_le_t (by positivity : (0:ℝ) ≤ T ^ 41 * Q)
          nlinarith
        have h2 : 2 * T * T ^ 41 * Q = 2 * T ^ 42 * Q := by ring
        nlinarith [mul_le_mul_of_nonneg_right pow_le_pow_11 (by positivity : (0:ℝ) ≤ Q)]
      have bounded_rational_projection_from_linear_map : 2 * c * T ^ 40 ≤ 2 * T ^ 43 * Q := by
        have pow_le_pow_15 : T ^ 41 ≤ T ^ 43 := pow_le_pow_right₀ analytic_approx (by norm_num)
        have h1 : 2 * c * T ^ 40 ≤ 2 * T * T ^ 40 := by nlinarith
        have h2 : 2 * T * T ^ 40 = 2 * T ^ 41 := by ring
        have h3 : T ^ 43 ≤ T ^ 43 * Q := le_mul_of_one_le_right (by positivity) h_q_plus_one_bound
        linarith
      linarith
    have hC : d * U * T ^ 40 ≤ qq := by
      have h1 : d * U * T ^ 40 ≤ T * U * T ^ 40 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdc.trans h_case) h_bound_56) h_growth_bound_6.le
      have h2 : T * U * T ^ 40 = U * T ^ 41 := by ring
      linarith
    have hA' : d * (2 * ((⌈X⌉₊ : ℕ) : ℝ) / U) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ u_pos_at_places, ← div_eq_inv_mul, le_div_iff₀ h_growth_bound_6]
      exact hA
    have hC' : d * (U / qq) ≤ (T ^ 40)⁻¹ := by
      rw [mul_div_assoc', div_le_iff₀ qq_pos, ← div_eq_inv_mul, le_div_iff₀ h_growth_bound_6]
      exact hC
    have hinv : 0 ≤ (T ^ 40)⁻¹ := inv_nonneg.mpr h_growth_bound_6.le
    rw [mul_add]
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.bounding_constant_existence
