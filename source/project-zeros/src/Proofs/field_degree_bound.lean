module

public import Proofs.sieve_construction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.filtration_vanishing_and_bilinear_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem extension_field_degree_at_least_one (E : main_structure_spectral_character_approximation L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.beta_T_bounds
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have beta_in_t : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ beta_in_t) hlo

theorem property_q1_holds : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure, spectral_character_approximation.is_admissible_packing E.w E.sc F.m F.q₁ := by
  refine ⟨0, fun E _ F => ?_⟩
  have h_lo_le_one := extension_field_degree_at_least_one E
  have h_beta_sq_le_lo : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have h := E.sc_lo_sq_bound
    unfold main_structure_spectral_character_approximation.Υ
    push_cast
    exact h
  have one_le_upsilon_2 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_q1_ge_one : 1 ≤ F.q₁ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_q1_le_q_3 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_q_bound_4 : F.q < (F.q₁ + 1) * E.Υ := by
    rw [F.q₁_eq]
    have h1 := Nat.div_add_mod F.q E.Υ
    have h2 := Nat.mod_lt F.q (show 0 < E.Υ by omega)
    nlinarith
  have hadm := F.adm
  unfold spectral_character_approximation.is_admissible_packing at hadm ⊢
  obtain ⟨-, coefficient_growth_bound⟩ := hadm
  obtain ⟨depth_bound_hypothesis, -, -⟩ := F.side
  refine ⟨?_, ?_⟩
  · have hlt : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by exact_mod_cast h_q_bound_4
    have from_membership : (1 : ℝ) ≤ F.q₁ := by exact_mod_cast h_q1_ge_one
    have upsilon_ge_one : (1 : ℝ) ≤ E.Υ := by exact_mod_cast one_le_upsilon_2
    have lo_le_upsilon : E.sc.lo ≤ E.Υ := by nlinarith
    rcases le_or_gt (E.sc.Y ^ F.m) 0 with ha | ha
    · have h := mul_le_mul_of_nonneg_right ha (le_trans zero_le_one h_lo_le_one)
      linarith
    · rcases Nat.lt_or_ge E.Υ 2 with lo_sq_bound | lo_sq_bound
      · have upsilon_eq_one : E.Υ = 1 := by omega
        have h_q_exp_bound : F.q₁ = F.q :=  by rw [F.q₁_eq, upsilon_eq_one, Nat.div_one]
        rw [upsilon_eq_one] at depth_bound_hypothesis lo_le_upsilon
        rw [h_q_exp_bound]
        push_cast at depth_bound_hypothesis lo_le_upsilon
        have h := mul_le_mul_of_nonneg_left lo_le_upsilon ha.le
        linarith
      · have h_sc_lo_sq : (2 : ℝ) ≤ E.Υ := by exact_mod_cast lo_sq_bound
        set a := E.sc.Y ^ F.m with a_norm_sq
        set u : ℝ := (E.Υ : ℝ) with hu
        set k : ℝ := (F.q₁ : ℝ) with hk
        have h1 : a * u ^ 3 < k + 1 := by
          by_contra hc
          push_neg at hc
          have := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ u by linarith)
          nlinarith
        have h2 : 4 * u ≤ u ^ 3 := by
          have hu2 : 4 ≤ u ^ 2 := by nlinarith
          have h := mul_le_mul_of_nonneg_left hu2 (by linarith : (0 : ℝ) ≤ u)
          calc 4 * u = u * 4 := by ring
            _ ≤ u * u ^ 2 := h
            _ = u ^ 3 := by ring
        have h3 : a * E.sc.lo ≤ a * u :=    mul_le_mul_of_nonneg_left lo_le_upsilon ha.le
        have h4 : a * (4 * u) ≤ a * u ^     3 := mul_le_mul_of_nonneg_left h2 ha.le
        nlinarith
  · have h_q1_ne_zero : (0 : ℝ) < F.q₁ := by exact_mod_cast h_q1_ge_one
    have nonvanishing_log_representation : Real.log F.q₁ ≤ Real.log F.q := Real.log_le_log h_q1_ne_zero (by exact_mod_cast h_q1_le_q_3)
    exact le_trans (mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)) coefficient_growth_bound

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.filtration_vanishing_and_bilinear_bound

end
