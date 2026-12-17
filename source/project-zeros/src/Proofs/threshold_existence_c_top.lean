module

public import Proofs.diophantine_approximation_stability
public import Proofs.spectral_approximation_bounds_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existence_of_threshold_c_top : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (a : bounded_measurable_function L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → bounded_measurable_function.is_pull_family E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.good_norm_condition m r E.top →
      E.parameter_size_constraints_complexity_degree_bounds m a E.top ∧ E.parameter_size_constraints_complexity_degree_bounds m a (E.complement_power E.υ) := by
  obtain ⟨c, hc⟩ := approximation_extension_fiber_decomposition.good_norm_gives_coverage (L := L)
  refine ⟨c, fun E hE m r a hm witt_map_eq hmn ha hr hS => ?_⟩
  have hadm := hc E hE m r E.top hm witt_map_eq hmn hr hS
  refine ⟨⟨hm, hmn, witt_map_eq, ha, hadm⟩, ⟨hm, hmn, witt_map_eq, ha, ?_⟩⟩
  obtain ⟨hS1, hS2, -⟩ := hS
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have ratio_eq_first_third : E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : E.P ^ E.υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := by
      have h2 : E.P ^ E.υ ≤ E.P ^ r * E.Υ ^ 2 := by
        show E.P ^ E.υ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2
        calc E.P ^ E.υ ≤ (E.P ^ E.υ) ^ 2 := Nat.le_self_pow (by norm_num) _
          _ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      exact h2.trans hS2
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  have nonpos_on_special_7 : E.complement_power E.υ * E.Υ = E.top := by
    show E.P ^ (⌈E.Z ^ 5⌉₊ - E.υ) * E.P ^ E.υ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add, Nat.sub_add_cancel ratio_eq_first_third]
  have htop : (E.complement_power E.υ : ℝ) * E.Υ = E.top := by exact_mod_cast nonpos_on_special_7
  have one_le_upsilon_2 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have h_lo_le_one : 1 ≤ E.sc.lo := by
    obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.beta_T_bounds
    have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
    have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
    have beta_in_t : 1 ≤ E.g.β * E.sc.T := by nlinarith
    exact le_trans (one_le_pow₀ beta_in_t) hlo
  have lo_le_upsilon : E.sc.lo ≤ E.Υ := by
    have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have h := E.sc_lo_sq_bound
      show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
      push_cast
      exact h
    nlinarith
  have moller_column_decomposition : (1 : ℝ) ≤ E.complement_power E.υ := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (E.complement_power E.υ))
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    · have h1 : E.sc.Y ^ m * E.Υ * E.Υ ≤ E.complement_power E.υ * E.Υ := by
        rw [htop]
        nlinarith
      have h2 : E.sc.Y ^ m * E.Υ ≤ E.complement_power E.υ := le_of_mul_le_mul_right h1 (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left lo_le_upsilon hnn) h2
  · have hle : (E.complement_power E.υ : ℝ) ≤ E.top := by
      rw [← htop]
      nlinarith
    have nonvanishing_log_representation : Real.log (E.complement_power E.υ) ≤ Real.log E.top := Real.log_le_log (by linarith) hle
    have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_left nonvanishing_log_representation moller_character_formula) hadm.2

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates

end
