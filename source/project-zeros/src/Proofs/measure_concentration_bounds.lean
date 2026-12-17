module

public import Proofs.predicate_height_bounds
public import Proofs.sup_convolution_approximation
public import Proofs.lattice_valuation_measure
public import Proofs.joint_measure_shifts

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.concentration_and_measure_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [valued_complete_lattice L]

theorem is_probability_measure_of_unit_discriminant (hm : top_val L = 1) (x : step_function_structure_entropy_decomposition_determinant L) : IsProbabilityMeasure x.pushforward_measure := by
  refine ⟨?_⟩
  have h := step_function_structure_entropy_decomposition_determinant.marginal_total_mass x
  rw [hm, measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

theorem bounded_support_ae (hm : top_val L = 1) {x : step_function_structure_entropy_decomposition_determinant L} {M : ℝ} (h : step_function_threshold_probabilistic_independence_bounds x M) :
    ∀ᵐ t ∂x.pushforward_measure, |t| ≤ M := by
  obtain ⟨hlo, hhi⟩ := h
  have fin_set_eq_iio : x.pushforward_measure (Set.Iio (-M)) = 0 := by
    have e := step_function_structure_entropy_decomposition_determinant.real_iio_eq_total_minus_step x (-M)
    rw [hlo, show val (⊤ : L) = top_val L from rfl, sub_self] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have h_tail_zero : ∀ a > M, x.pushforward_measure (Set.Ici a) = 0 := by
    intro a ha
    have e := step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step x a
    rw [hhi a ha, valued_complete_lattice.val_bot] at e
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 e
  have h_integrable_on_4 : x.pushforward_measure (Set.Ioi M) = 0 := by
    have hU : Set.Ioi M = ⋃ n : ℕ, Set.Ici (M + 1 / ((n : ℝ) + 1)) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hU]
    exact measure_iUnion_null fun n => h_tail_zero _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (measure_union_null fin_set_eq_iio h_integrable_on_4)
  simp only [Set.mem_setOf_eq, not_le] at ht
  rcases lt_abs.1 ht with h' | h'
  · exact Or.inr h'
  · exact Or.inl (show t < -M by linarith)

theorem integral_equals_mean (x : step_function_structure_entropy_decomposition_determinant L) : ∫ t, t ∂x.pushforward_measure = x.step_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.x_mean_via_measure x x, ← step_function_structure_entropy_decomposition_determinant.joint_measure_fst_marginal_eq x x,
    integral_map measurable_fst.aemeasurable measurable_id'.aestronglyMeasurable]

theorem concentration_inequality_concentration_and_measure_bounds (hm : top_val L = 1) {x : step_function_structure_entropy_decomposition_determinant L} {M s K : ℝ} (hM : step_function_threshold_probabilistic_independence_bounds x M) (hs : 0 < s)
    (hp : ∫ t, Real.exp (s * t) ∂x.pushforward_measure ≤ K) (hn : ∫ t, Real.exp (-s * t) ∂x.pushforward_measure ≤ K) (T : ℝ≥0) :
    dist x (x.is_rat_trunc T) ^ 2 ≤ M ^ 2 * (2 * K * Real.exp (-(s * T))) := by
  haveI := is_probability_measure_of_unit_discriminant hm x
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := bounded_support_ae hm hM
  rw [step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared]
  have hT : (0 : ℝ) ≤ T := T.2
  have h_level_bound_2 : ∀ r : ℝ, Integrable (fun a : ℝ => Real.exp (r * a)) x.pushforward_measure := fun r =>
    (integrable_const (Real.exp (|r| * M))).mono'
      (by fun_prop : Measurable fun a : ℝ => Real.exp (r * a)).aestronglyMeasurable (by
        filter_upwards [homogeneous_poly_eval_bound_galois_valuation_analytic_structure] with a ha
        rw [Real.norm_eq_abs, Real.abs_exp]
        refine Real.exp_le_exp.2 (le_trans (le_abs_self _) ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ha (abs_nonneg r))
  have hL : Integrable (fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2) x.pushforward_measure :=
    (integrable_const (M ^ 2)).mono' (by fun_prop : Measurable fun a : ℝ => (max (|a| - (T : ℝ)) 0) ^ 2).aestronglyMeasurable (by
      filter_upwards [homogeneous_poly_eval_bound_galois_valuation_analytic_structure] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [abs_nonneg a]) (le_trans (abs_nonneg a) ha)) 2)
  have v_le_bound_expr : ∀ᵐ a ∂x.pushforward_measure, (max (|a| - (T : ℝ)) 0) ^ 2 ≤
      M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
    filter_upwards [homogeneous_poly_eval_bound_galois_valuation_analytic_structure] with a ha
    rcases le_or_gt (|a|) (T : ℝ) with h | h
    · rw [max_eq_right (by linarith)]
      have : 0 ≤ M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by positivity
      simpa using this
    · rw [max_eq_left (by linarith)]
      have h0 : 0 ≤ |a| - (T : ℝ) := by linarith
      have h1 : (|a| - (T : ℝ)) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
      have he : Real.exp (s * |a|) ≤ Real.exp (s * a) + Real.exp (-s * a) := by
        rcases le_total 0 a with h' | h'
        · rw [abs_of_nonneg h']
          linarith [Real.exp_pos (-s * a)]
        · rw [abs_of_nonpos h', show s * -a = -s * a by ring]
          linarith [Real.exp_pos (s * a)]
      have h2 : 1 ≤ Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) := by
        calc (1 : ℝ) ≤ Real.exp (-(s * T)) * Real.exp (s * |a|) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith)
          _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg M)
      rw [mul_one] at h3
      linarith [h1, h3, show M ^ 2 * (Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a))) =
        M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) by ring]
  calc ∫ a, (max (|a| - (T : ℝ)) 0) ^ 2 ∂x.pushforward_measure
        ≤ ∫ a, M ^ 2 * Real.exp (-(s * T)) * (Real.exp (s * a) + Real.exp (-s * a)) ∂x.pushforward_measure :=
          integral_mono_ae hL (((h_level_bound_2 s).add (h_level_bound_2 (-s))).const_mul _) v_le_bound_expr
    _ = M ^ 2 * Real.exp (-(s * T)) * (∫ a, Real.exp (s * a) ∂x.pushforward_measure + ∫ a, Real.exp (-s * a) ∂x.pushforward_measure) := by
          rw [integral_const_mul, integral_add (h_level_bound_2 s) (h_level_bound_2 (-s))]
    _ ≤ M ^ 2 * Real.exp (-(s * T)) * (K + K) :=
          mul_le_mul_of_nonneg_left (add_le_add hp hn) (by positivity)
    _ = M ^ 2 * (2 * K * Real.exp (-(s * T))) := by ring

end spectral_character_approximation.concentration_and_measure_bounds
