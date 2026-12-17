module

public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.stepped_function_inequalities

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}

theorem integral_exp_bound_stepped_function_inequalities (hx : 1 ≤ tendsto_to_zero_transverse_tendsto.x) (ν : Fin tendsto_to_zero_transverse_tendsto.N) (τ : L ≃ₐ[ℚ] L) :
    ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x,
        stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ^ 2 * Real.exp (-u) ≤
      (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η)) := by
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have nonvanishing_log_representation : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg hx
  have h_choice_4 : 0 ≤ (tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have h_col_exists : ∀ u, u < (tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η →
      stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u = 0 := by
    intro u hu
    simp [stepped_function_value, not_le.mpr hu]
  have height_bound_bil : ∀ u, stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ^ 2 ≤ (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 := by
    intro u
    simp only [stepped_function_value]
    split_ifs
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast tendsto_to_zero_transverse_tendsto.psi_upper_bound ν τ _) 2
    · rw [zero_pow two_ne_zero]
      positivity
  have hE : ∀ p q : ℝ, ∫ u in p..q, Real.exp (-u) = Real.exp (-p) - Real.exp (-q) := by
    intro p q
    rw [intervalIntegral.integral_comp_neg (fun u => Real.exp u), integral_exp]
  have hR : 0 ≤ (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η)) := by positivity
  suffices H : ∀ f : ℝ → ℝ,
      (∀ u, f u = stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ^ 2 * Real.exp (-u)) →
      ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, f u ≤ (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η)) from
    H (fun u => stepped_function_value tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν) u ^ 2 * Real.exp (-u)) (fun _ => rfl)
  intro f hfe
  have rational_in_zmultiples_implies_zero : ∀ u, u < (tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η → f u = 0 := by
    intro u hu
    rw [hfe, h_col_exists u hu]
    ring
  have hfb : ∀ u, f u ≤ (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-u) := by
    intro u
    rw [hfe]
    exact mul_le_mul_of_nonneg_right (height_bound_bil u) (Real.exp_pos _).le
  by_cases hf : IntervalIntegrable f MeasureTheory.volume 0 (Real.log tendsto_to_zero_transverse_tendsto.x)
  swap
  · rw [intervalIntegral.integral_undef hf]
    exact hR
  rcases le_or_gt ((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η) (Real.log tendsto_to_zero_transverse_tendsto.x) with hle | hlt
  · have h1 : IntervalIntegrable f MeasureTheory.volume 0 ((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le h_choice_4, Set.uIcc_of_le nonvanishing_log_representation]
        exact Set.Icc_subset_Icc le_rfl hle)
    have h2 : IntervalIntegrable f MeasureTheory.volume ((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η) (Real.log tendsto_to_zero_transverse_tendsto.x) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le nonvanishing_log_representation]
        exact Set.Icc_subset_Icc h_choice_4 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have A : ∫ u in (0 : ℝ)..((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η), f u ≤
        ∫ u in (0 : ℝ)..((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η), (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo h_choice_4 h1 intervalIntegrable_const
        (fun u hu => (rational_in_zmultiples_implies_zero u hu.2).le)
    have B : ∫ u in ((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η)..Real.log tendsto_to_zero_transverse_tendsto.x, f u ≤
        ∫ u in ((tendsto_to_zero_transverse_tendsto.start ν : ℝ) * tendsto_to_zero_transverse_tendsto.η)..Real.log tendsto_to_zero_transverse_tendsto.x, (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-u) :=
      intervalIntegral.integral_mono_on hle h2
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u _ => hfb u)
    rw [intervalIntegral.integral_zero] at A
    rw [intervalIntegral.integral_const_mul, hE] at B
    have hpos : 0 ≤ (tendsto_to_zero_transverse_tendsto.num ν : ℝ) ^ 2 * Real.exp (-Real.log tendsto_to_zero_transverse_tendsto.x) := by positivity
    nlinarith
  · have A : ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, f u ≤ ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo nonvanishing_log_representation hf intervalIntegrable_const
        (fun u hu => (rational_in_zmultiples_implies_zero u (hu.2.trans hlt)).le)
    rw [intervalIntegral.integral_zero] at A
    linarith

end spectral_character_approximation.stepped_function_inequalities
