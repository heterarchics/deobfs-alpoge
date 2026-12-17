module
public import Proofs.swap_decomposition_weight_lift
public import Proofs.weighted_indicator_integral

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.step_function_evaluation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] in
theorem swap_none_returns_first (x y : ν) (hxy : x ≠ y) : decode_node x y hxy none = x := rfl

omit [Fintype ν] in
theorem decode_inr_restructure (x y : ν) (hxy : x ≠ y) (u : Unit) : decode_node x y hxy (some (.inr u)) = y := rfl

theorem coefficient_evaluation_formula_step_function_evaluation {g : Parameters} (S : CoefficientData g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i) (m : ℕ) :
    S.iterative_join m μ = if m < S.f i then S.φ i else 0 := by
  unfold CoefficientData.iterative_join
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro j _ hji
    have hj : μ ∉ g.scaled_indicator j := fun h => Set.disjoint_left.mp (weighted_indicator_integral.sequence_sets_disjoint g hji) h hμ
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

theorem eval_zero_outside_spectrum {g : Parameters} (S : CoefficientData g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.scaled_indicator i) (m : ℕ) :
    S.iterative_join m μ = 0 := by
  unfold CoefficientData.iterative_join
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.mp hi)]

theorem eval_in_interval_gives_indicator {g : Parameters} (S : CoefficientData g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i)
    (h1 : S.φ i = 1) (m : ℕ) : (S.iterative_join m μ : ℝ) = if m < S.f i then 1 else 0 := by
  rw [coefficient_evaluation_formula_step_function_evaluation S hi hμ, h1]
  split_ifs <;> simp

theorem eval_measurable {g : Parameters} (S : CoefficientData g) (m : ℕ) : Measurable fun μ => (S.iterative_join m μ : ℝ) := by
  apply measurable_coe_nnreal_real.comp
  show Measurable fun μ => ∑ i ∈ Finset.range g.K, (if m < S.f i then S.φ i * (g.scaled_indicator i).indicator 1 μ else 0)
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : m < S.f i
  · simp only [hc, ite_true]
    exact measurable_const.mul (measurable_one.indicator (by unfold Parameters.scaled_indicator; exact measurableSet_Ioc))
  · simp only [hc, ite_false]
    exact measurable_const

theorem differing_component_in_interval {g : Parameters} {A B : CoefficientData g} {lo hi : ℝ} (hD : compatible_pair_with_bounds A B lo hi) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.scaled_indicator i) (kernel_nonzero : A.f i ≠ B.f i) : lo < μ ∧ μ ≤ hi := by
  obtain ⟨h1, h2⟩ := (hD i).2.2.2 kernel_nonzero
  have hμ' := hμ
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hμ'
  unfold exponential_weight_main_existence_theorem at h1 h2
  push_cast at h2
  exact ⟨lt_of_le_of_lt h1 hμ'.1, hμ'.2.trans h2⟩

theorem eval_difference_dichotomy {g : Parameters} {A B : CoefficientData g} {lo hi : ℝ} (hD : compatible_pair_with_bounds A B lo hi) (hφ : ∀ i, A.φ i = 1)
    (m : ℕ) (μ : ℝ) :
    (A.iterative_join m μ : ℝ) - B.iterative_join m μ = 0 ∨
      ∃ i < g.K, μ ∈ g.scaled_indicator i ∧ A.f i ≠ B.f i ∧ (A.iterative_join m μ : ℝ) - B.iterative_join m μ = 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.scaled_indicator i
  · obtain ⟨i, h_dim_extension, hμ⟩ := h
    obtain ⟨phi_decomposition, h2, h3, -⟩ := hD i
    rw [eval_in_interval_gives_indicator A h_dim_extension hμ (hφ i), eval_in_interval_gives_indicator B h_dim_extension hμ (by rw [← phi_decomposition]; exact hφ i)]
    by_cases hA : m < A.f i
    · by_cases b_le_approximation : m < B.f i
      · left; simp [hA, b_le_approximation]
      · right; exact ⟨i, h_dim_extension, hμ, by omega, by simp [hA, b_le_approximation]⟩
    · have b_le_approximation : ¬ m < B.f i := by omega
      left; simp [hA, b_le_approximation]
  · push Not at h
    left; simp [eval_zero_outside_spectrum A h, eval_zero_outside_spectrum B h]

theorem scaled_eval_difference_bounded {g : Parameters} {A B : CoefficientData g} {lo hi matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} (hD : compatible_pair_with_bounds A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_key_result_3 : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (m : ℕ) (μ : ℝ) :
    0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((A.iterative_join m μ : ℝ) - B.iterative_join m μ) ∧
      matrix_entrywise_analytic_analytic_matrix_implicit_function * ((A.iterative_join m μ : ℝ) - B.iterative_join m μ) ≤ (Set.Ioc lo hi).indicator (fun _ => matrix_entrywise_analytic_analytic_matrix_implicit_function) μ := by
  rcases eval_difference_dichotomy hD hφ m μ with h0 | ⟨i, -, hμ, kernel_nonzero, h1⟩
  · rw [h0, mul_zero]
    exact ⟨le_rfl, Set.indicator_nonneg (fun _ _ => h_key_result_3) μ⟩
  · have hw := differing_component_in_interval hD hμ kernel_nonzero
    rw [h1, mul_one, Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
    exact ⟨h_key_result_3, le_rfl⟩

theorem sum_scaled_eval_difference_bounded {g : Parameters} {A B : CoefficientData g} {lo hi matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} (hD : compatible_pair_with_bounds A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_key_result_3 : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (n : ℕ) (μ : ℝ) :
    ∑ m ∈ Finset.range n, matrix_entrywise_analytic_analytic_matrix_implicit_function * ((A.iterative_join m μ : ℝ) - B.iterative_join m μ) ≤
      (Set.Ioc lo hi).indicator (fun _ => matrix_entrywise_analytic_analytic_matrix_implicit_function) μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.scaled_indicator i
  · obtain ⟨i, h_dim_extension, h_is_integral_9⟩ := hμ
    obtain ⟨phi_decomposition, h2, h3, -⟩ := hD i
    have hAv := eval_in_interval_gives_indicator A h_dim_extension h_is_integral_9 (hφ i)
    have h_special_eigvec := eval_in_interval_gives_indicator B h_dim_extension h_is_integral_9 (by rw [← phi_decomposition]; exact hφ i)
    by_cases he : A.f i = B.f i
    · have h0 : ∀ m, matrix_entrywise_analytic_analytic_matrix_implicit_function * ((A.iterative_join m μ : ℝ) - B.iterative_join m μ) = 0 := fun m => by simp [hAv, h_special_eigvec, he]
      simp only [h0, Finset.sum_const_zero]
      exact Set.indicator_nonneg (fun _ _ => h_key_result_3) μ
    · have hw := differing_component_in_interval hD h_is_integral_9 he
      rw [Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
      calc ∑ m ∈ Finset.range n, matrix_entrywise_analytic_analytic_matrix_implicit_function * ((A.iterative_join m μ : ℝ) - B.iterative_join m μ)
          ≤ ∑ m ∈ Finset.range n, matrix_entrywise_analytic_analytic_matrix_implicit_function * (if m = B.f i then 1 else 0) := by
            refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ h_key_result_3
            rw [hAv, h_special_eigvec]
            split_ifs <;> first | (norm_num; done) | (exfalso; omega)
        _ ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function := by
            rw [← Finset.mul_sum, Finset.sum_ite_eq']
            split_ifs <;> simp [h_key_result_3]
  · push Not at hμ
    simp only [eval_zero_outside_spectrum A hμ, eval_zero_outside_spectrum B hμ, NNReal.coe_zero, sub_self, mul_zero,
      Finset.sum_const_zero]
    exact Set.indicator_nonneg (fun _ _ => h_key_result_3) μ

theorem integrated_sum_bounded_by_scalar_hi {g : Parameters} {A B : CoefficientData g} {lo hi matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} (hD : compatible_pair_with_bounds A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_key_result_3 : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), matrix_entrywise_analytic_analytic_matrix_implicit_function * ((A.iterative_join m μ : ℝ) - B.iterative_join m μ) ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * hi := by
  have h_sum_bound_8 : Integrable ((Set.Ioc lo hi).indicator fun _ => matrix_entrywise_analytic_analytic_matrix_implicit_function) := by
    have hc : IntegrableOn (fun _ : ℝ => matrix_entrywise_analytic_analytic_matrix_implicit_function) (Set.Ioc lo hi) :=
      (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hc.integrable_indicator measurableSet_Ioc
  have hI : ∀ m, Integrable (fun μ => matrix_entrywise_analytic_analytic_matrix_implicit_function * ((A.iterative_join m μ : ℝ) - B.iterative_join m μ)) (volume.restrict (Set.Ioi 0)) :=
    fun m => Integrable.mono' h_sum_bound_8.restrict
      (measurable_const.mul ((eval_measurable A m).sub (eval_measurable B m))).aestronglyMeasurable
      (ae_of_all _ fun μ => by
        rw [Real.norm_of_nonneg (scaled_eval_difference_bounded hD hφ h_key_result_3 m μ).1]
        exact (scaled_eval_difference_bounded hD hφ h_key_result_3 m μ).2)
  rw [← integral_finsetSum _ fun m _ => hI m]
  calc ∫ μ in Set.Ioi (0 : ℝ), ∑ m ∈ Finset.range n, matrix_entrywise_analytic_analytic_matrix_implicit_function * ((A.iterative_join m μ : ℝ) - B.iterative_join m μ)
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc lo hi).indicator (fun _ => matrix_entrywise_analytic_analytic_matrix_implicit_function) μ :=
        integral_mono (integrable_finsetSum _ fun m _ => hI m) h_sum_bound_8.restrict
          (fun μ => sum_scaled_eval_difference_bounded hD hφ h_key_result_3 n μ)
    _ ≤ ∫ μ, (Set.Ioc lo hi).indicator (fun _ => matrix_entrywise_analytic_analytic_matrix_implicit_function) μ :=
        setIntegral_le_integral h_sum_bound_8 (ae_of_all _ fun μ => Set.indicator_nonneg (fun _ _ => h_key_result_3) μ)
    _ ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * hi := by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal', mul_comm]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) hhi) h_key_result_3

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ}
  {signed_divisors : structured_data w sc g c (composite_structure x y) Unit (dependent_type_on_complement w algebraic_closure_Q_in_C x y) (uniform_ball w.D (algebraic_closure_Q_in_C y)) (algebraic_closure_Q_in_C x) (lifted_weight_fn algebraic_closure_Q_in_C x y)}

variable {lo hi : ℝ}

theorem gap_bound_from_condition (h : is_trivial_section (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (h_key_result_3 : g.β ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function)
    (consistency_condition_masking : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ lo ∨ matrix_entrywise_analytic_analytic_matrix_implicit_function = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ kernel_nonzero
  rw [hA τ, hB τ] at kernel_nonzero ⊢
  rcases eval_difference_dichotomy hD hφ m μ with h0 | ⟨i, -, hμ, hne', h1⟩
  · exact absurd h0 kernel_nonzero
  · rw [h1, mul_one]
    have hw := differing_component_in_interval hD hμ hne'
    have h_complexity_bound_5 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ lo := consistency_condition_masking.elim id fun e => by rw [e]; exact hlo
    exact ⟨(div_le_self g.beta_pos_x.le (one_le_pow₀ hT)).trans h_key_result_3, h_complexity_bound_5.trans hw.1.le⟩

theorem interval_bound_from_condition (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) (h : is_trivial_section (g := g) a x y τ lo hi) : signed_divisors.parameter_conditions lo hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_weighted_bound_5
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ kernel_nonzero
  simp only [ha, hτ, swap_none_returns_first, decode_inr_restructure, hA, hB] at kernel_nonzero
  rcases eval_difference_dichotomy hD hφ m μ with h0 | ⟨i, -, hμ, hne', -⟩
  · exact absurd h0 kernel_nonzero
  · exact (differing_component_in_interval hD hμ hne').imp le_of_lt id

theorem d1_upper_bound_by_hi (h_weighted_bound_5 : decomposition_data_prop x y hxy X a τ matrix_entrywise_analytic_analytic_matrix_implicit_function signed_divisors) (h : is_trivial_section (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : signed_divisors.D₁ ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_weighted_bound_5
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  have h_sup_nonneg : 0 ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := g.beta_pos_x.le.trans signed_divisors.beta_le_complexity
  have hb : ∀ m μ, ((signed_divisors.b (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ) m μ) =
      signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * (((A τ).iterative_join m μ : ℝ) - (B τ).iterative_join m μ) := by
    intro m μ
    simp only [structured_data.b, ha, hτ, swap_none_returns_first, decode_inr_restructure, hA, hB, NNReal.coe_mul,
      Real.coe_toNNReal _ h_sup_nonneg]
    ring
  unfold structured_data.D₁ integrated_difference_real
  simp only [hb]
  exact integrated_sum_bounded_by_scalar_hi hD hφ h_sup_nonneg hlo.1 hlo.2 sc.n

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.step_function_evaluation
