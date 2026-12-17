module
public import Proofs.norm_coverage_condition
public import Proofs.field_parameter_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace weight_function_vanishing_and_bound

theorem weight_function_zero_for_nonzero_m (g : Parameters) (iA : ℕ) (Q : ℝ) {m : ℕ} (hm : m ≠ 0) (μ : ℝ) :
    auxiliary_nonneg_function g iA Q m μ = 0 := by
  simp [auxiliary_nonneg_function, Parameters.interval_indicator_sum, hm]

theorem weight_function_bound_by_Q (g : Parameters) (iA n : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    single_weight_integral_sum n (auxiliary_nonneg_function g iA Q) ≤ Q := by
  obtain ⟨-, -, hle, hsupp⟩ := sieve_step_bound g iA hQ
  set lo := exponential_weight_main_existence_theorem g (iA + 1) with hlo
  set hi := exponential_weight_main_existence_theorem g iA * Q * Real.exp (-g.η) with hhi
  have hb := g.beta_pos_x
  have h_lo_nonneg_2 : 0 < lo := mul_pos hb (Real.exp_pos _)
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := by linarith
  have h_hi_le_lo_q : hi ≤ lo * Q := by
    have h1 : Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η) ≤ Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [g.h_eta_pos_3]
    have h_b_ne_zero_2 : 0 ≤ g.β * Q := mul_nonneg hb.le h_log_height_nonneg_2
    simp only [hhi, hlo, exponential_weight_main_existence_theorem]
    calc g.β * Real.exp ((iA : ℝ) * g.η) * Q * Real.exp (-g.η)
        = g.β * Q * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η)) := by ring
      _ ≤ g.β * Q * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_le_mul_of_nonneg_left h1 h_b_ne_zero_2
      _ = g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) * Q := by ring
  set G : ℝ → ℝ := (Set.Ioc lo hi).indicator (fun _ => lo⁻¹) with h_zero_2
  have h_min_spec : ∀ μ, 0 ≤ G μ := fun μ => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr h_lo_nonneg_2.le) μ
  have hnn : ∀ μ, 0 ≤ (auxiliary_nonneg_function g iA Q 0 μ : ℝ) / μ := by
    intro μ
    by_cases h0 : auxiliary_nonneg_function g iA Q 0 μ = 0
    · simp [h0]
    · have hμ : 0 < μ := h_lo_nonneg_2.trans (hsupp 0 μ h0).1
      exact div_nonneg (NNReal.coe_nonneg _) hμ.le
  have existence_special_eigenvector : ∀ μ, (auxiliary_nonneg_function g iA Q 0 μ : ℝ) / μ ≤ G μ := by
    intro μ
    by_cases h0 : auxiliary_nonneg_function g iA Q 0 μ = 0
    · simpa [h0] using h_min_spec μ
    · obtain ⟨h1, h2⟩ := hsupp 0 μ h0
      have hμ : 0 < μ := h_lo_nonneg_2.trans h1
      have hmem : μ ∈ Set.Ioc lo hi := ⟨h1, h2⟩
      rw [h_zero_2, Set.indicator_of_mem hmem]
      have ha : (auxiliary_nonneg_function g iA Q 0 μ : ℝ) ≤ 1 := by exact_mod_cast hle 0 μ
      calc (auxiliary_nonneg_function g iA Q 0 μ : ℝ) / μ ≤ 1 / μ := div_le_div_of_nonneg_right ha hμ.le
        _ ≤ 1 / lo := one_div_le_one_div_of_le h_lo_nonneg_2 h1.le
        _ = lo⁻¹ := one_div lo
  have h_integrable_on_2 : Integrable G := by
    rw [h_zero_2]
    exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have h_g_eq : ∫ μ, G μ = volume.real (Set.Ioc lo hi) * lo⁻¹ := by
    rw [h_zero_2, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  have hvol : volume.real (Set.Ioc lo hi) ≤ lo * Q := by
    rw [Real.volume_real_Ioc]
    exact max_le (by linarith) (mul_nonneg h_lo_nonneg_2.le h_log_height_nonneg_2)
  have integral_bound : ∫ μ in Set.Ioi (0 : ℝ), (auxiliary_nonneg_function g iA Q 0 μ : ℝ) / μ ≤ Q := by
    calc ∫ μ in Set.Ioi (0 : ℝ), (auxiliary_nonneg_function g iA Q 0 μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), G μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) h_integrable_on_2.integrableOn
            (Filter.Eventually.of_forall existence_special_eigenvector)
      _ ≤ ∫ μ, G μ := setIntegral_le_integral h_integrable_on_2 (Filter.Eventually.of_forall h_min_spec)
      _ = volume.real (Set.Ioc lo hi) * lo⁻¹ := h_g_eq
      _ ≤ lo * Q * lo⁻¹ := mul_le_mul_of_nonneg_right hvol (inv_nonneg.mpr h_lo_nonneg_2.le)
      _ = Q := by field_simp
  unfold single_weight_integral_sum
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h_log_height_nonneg_2
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · exact integral_bound
    · intro m _ hm
      simp [weight_function_zero_for_nonzero_m g iA Q hm]

end weight_function_vanishing_and_bound

namespace weight_evaluation_and_degree_bounds

theorem field_element_degree_bound {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ) (α : κ) :
    single_weight_integral_sum sc.n (auxiliary_nonneg_function g (K.iA α) (prime_power_exponent p)) ≤ r_val := by
  obtain ⟨-, h_q_plus_one_bound, pair_second_component, -⟩ := field_parameter_bounds_and_existence.field_parameter_bounds K
  exact (weight_function_vanishing_and_bound.weight_function_bound_by_Q g (K.iA α) sc.n h_q_plus_one_bound).trans pair_second_component

end weight_evaluation_and_degree_bounds

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
