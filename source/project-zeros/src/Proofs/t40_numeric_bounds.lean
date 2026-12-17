module

public import Proofs.auxiliary_scaling_construction

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

variable {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → CoefficientData g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem four_t40_bounds_and_card_log_bound (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) (hq : ∀ α, Real.log (q α) ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ 1 / (ST.h : ℝ) ≤ 4 * (sc.T ^ 40)⁻¹ ∧ 2 / (ST.h : ℝ) ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (ZMod (ST.h * ST.D α))) ≤ ST.scale_params_2.T) ∧
      ∀ α (d : ZMod (ST.h * ST.D α)), |(((-((P : ℤ) * (d.val : ℤ))) : ℤ) : ℝ)| ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have h_growth_bound_6 : 0 < sc.T ^ 40 := pow_pos valuation_subring_integral 40
  have hh : sc.T ^ 40 ≤ (ST.h : ℝ) := ST.t_pow_le_h
  have hinv : (ST.h : ℝ)⁻¹ ≤ (sc.T ^ 40)⁻¹ := inv_anti₀ h_growth_bound_6 hh
  have sigma_zero_result : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr h_growth_bound_6.le
  have hP : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have pow_pos_bound_2 : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ h_growth_bound_6.ne', one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have pow_k_eq_16 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ analytic_approx (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) pow_k_eq_16
    linarith
  · rw [one_div]; linarith
  · rw [div_eq_mul_inv]; linarith
  · intro α
    rw [ZMod.card, ST.t_eq_two_sc_t.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ analytic_approx
      have h2 : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ (P : ℝ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
        _ = (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.q_lower_bound_3 α
    have nonvanishing_log_representation : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    linarith [hq α]
  · intro α d
    have boolean_component_weight : (d.val : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (ZMod.val_lt d).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (P : ℝ) * ST.h * ST.D α := by positivity
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    calc (P : ℝ) * (d.val : ℝ) ≤ (P : ℝ) * ((ST.h : ℝ) * ST.D α) := by gcongr
      _ = (P : ℝ) * ST.h * ST.D α := by ring
      _ ≤ 4 * sc.T * ((P : ℝ) * ST.h * ST.D α) := by nlinarith
      _ = 4 * (sc.T ^ 40)⁻¹ * ((P : ℝ) * ST.h * ST.D α * sc.T ^ 41) := by
        rw [show 4 * (sc.T ^ 40)⁻¹ * ((P : ℝ) * ST.h * ST.D α * sc.T ^ 41) =
          4 * ((P : ℝ) * ST.h * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, pow_pos_bound_2]
        ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by gcongr; exact ST.q_lower_bound_3 α

end additive_combinatorics_sieve
