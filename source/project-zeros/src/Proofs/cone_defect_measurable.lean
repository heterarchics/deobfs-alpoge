module
public import Proofs.tensor_solution_construction
public import Proofs.chebyshev_energy_correction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.cone_scaled_decomposition

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem measurable_cone_scaled_decomposition (a : ℝ) (e : ℕ) : Measurable (defect_function a e) := by
  unfold defect_function
  exact Continuous.measurable (by fun_prop)

theorem nonneg_cone_scaled_decomposition (a : ℝ) (e : ℕ) (μ : ℝ) : 0 ≤ defect_function a e μ := le_max_left _ _

theorem upper_bound_cone_scaled_decomposition {a μ : ℝ} (ha : 0 ≤ a) (e : ℕ) (hμ : μ < 0.76 * a) : defect_function a e μ ≤ a := by
  unfold defect_function
  have := abs_nonneg (a - e * μ)
  exact max_le ha (by linarith)

theorem bounded_by_half_r_cone_scaled_decomposition (i : Fin (r + 1)) : spectral_character_approximation.cone_evaluation_bounds.density_x r i ≤ r / 2 := by
  unfold spectral_character_approximation.cone_evaluation_bounds.density_x
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  linarith

theorem measurable_set_transform (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (exceptional_mu_set a B e) := by
  unfold exceptional_mu_set large_mu_set
  refine (hB.diff ?_).inter ?_
  · exact measurableSet_Ici
  · exact measurableSet_lt (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))

theorem complement_union_sets_measurable (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (complement_union_sets a lo B) := by
  unfold complement_union_sets
  refine (MeasurableSet.union ?_ (Finset.measurableSet_biUnion _ fun e _ => measurable_set_transform a hB e)).compl
  unfold large_mu_set
  exact measurableSet_Ici

theorem from_L (L : tensor_parameter_structure p n) : all_satisfy_predicate n (tensor_entry_construction r L.a L.b L.c) :=
  spectral_character_approximation.lattice_approximation_constructions.chebyshev_energy_correction_bounds.transformed_lattice_is_chebyshev_energy_correction_bounds_2 L

theorem from_L_with_set (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    all_satisfy_predicate n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) := by
  obtain ⟨preservation, ⟨centralizer_extension, hBc⟩, hca, _⟩ := L.truncated_sequence_prop
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have ideal_restriction_norm_bound := measurable_set_transform (L.a : ℝ) hB e
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (centralizer_extension + r / 2) + L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ ideal_restriction_norm_bound
    by_cases hm : m < L.integral_closure_level_bounds
    · simp only [hm, ↓reduceIte]
      have hc := preservation m
      have hg := measurable_cone_scaled_decomposition (L.a : ℝ) e
      fun_prop
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · simp only [indicator_weighted_function, Set.indicator]
    split_ifs with hμ hm
    · apply Real.toNNReal_le_toNNReal
      have h_valuation_eq_2 : μ < 0.76 * (L.a : ℝ) := by
        have h := hμ.1.2
        simp only [large_mu_set, Set.mem_setOf_eq, not_le] at h
        exact h
      have hc : (L.c m μ : ℝ) ≤ centralizer_extension := by exact_mod_cast hBc m μ
      have hg0 := nonneg_cone_scaled_decomposition (L.a : ℝ) e μ
      have hg := upper_bound_cone_scaled_decomposition ha e h_valuation_eq_2
      have h1 : defect_function L.a e μ * spectral_character_approximation.cone_evaluation_bounds.density_x r i ≤ defect_function L.a e μ * (r / 2) :=
        mul_le_mul_of_nonneg_left (bounded_by_half_r_cone_scaled_decomposition i) hg0
      have h2 : defect_function L.a e μ * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * centralizer_extension := mul_le_mul_of_nonneg_left hc ha
      have h4 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
    · exact zero_le'
  · simp only [indicator_weighted_function, Set.indicator]
    split_ifs with hμ h1 h2
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      linarith
    all_goals first
      | exact zero_le'
      | exact le_refl _
      | exact absurd (by omega : m < L.integral_closure_level_bounds) h2
  · funext μ
    have hD : ¬ m < L.integral_closure_level_bounds := by
      have := L.valuation_le_n
      omega
    simp [indicator_weighted_function, hD]

theorem measurable_set_measure_bound (L : tensor_parameter_structure p n) {B : Set ℝ} (hB : MeasurableSet B) :
    all_satisfy_predicate n (complement_indicator_function r L.a L.lo L.b L.c B) := by
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, _, hba, hbz⟩ := L.valuation_growth_b
  obtain ⟨preservation, ⟨centralizer_extension, hBc⟩, hca, hcz⟩ := L.truncated_sequence_prop
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h_prod_bound := complement_union_sets_measurable (L.a : ℝ) L.lo hB
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (centralizer_extension + r)).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ h_prod_bound
    have hb := main_result_assembled_ultrametric_germ_davenport m
    have hc := preservation m
    fun_prop
  · simp only [complement_indicator_function, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ centralizer_extension := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.b_le_one m μ
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * centralizer_extension := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      nlinarith
    · exact zero_le'
  · simp only [complement_indicator_function, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have hb : (L.b (m + 1) μ : ℝ) ≤ L.b m μ := by exact_mod_cast hba m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b (m + 1) μ ≤ L.a * r * L.b m μ :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg ha hr)
      nlinarith
    · exact le_refl _
  · funext μ
    have corollary_Q : L.b m = 0 := hbz m (L.valuation_le_n.trans hm)
    have hc0 : L.c m = 0 := hcz m (L.valuation_le_n.trans hm)
    simp [complement_indicator_function, corollary_Q, hc0]

end spectral_character_approximation.lattice_approximation_constructions.cone_scaled_decomposition
