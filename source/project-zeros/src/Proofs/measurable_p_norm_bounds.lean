module
public import Proofs.digit_approximation
public import Proofs.probabilistic_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem indicator_commutes_with_op_k (k : ℕ) (s : Set ℝ) (f : ℝ → ℝ≥0) :
    upper_bound_function_additive_combinatorics_sieve k (s.indicator f) = s.indicator (upper_bound_function_additive_combinatorics_sieve k f) := by
  funext μ
  by_cases h : μ ∈ s
  · simp [upper_bound_function_additive_combinatorics_sieve, Set.indicator_of_mem h]
  · simp [upper_bound_function_additive_combinatorics_sieve, Set.indicator_of_notMem h]

theorem scaling_divides_p_norm (p : ℕ) (γ : ℝ → ℝ≥0) (c : ℝ≥0) : step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ => γ μ / c) = c⁻¹ • step_indicator_diff_orthogonal_pair_lattice_steps p γ := by
  funext μ
  by_cases h : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
  · simp [step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem h, div_eq_inv_mul]
  · simp [step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem h]

theorem measurable_op_k (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (upper_bound_function_additive_combinatorics_sieve k f) := by
  unfold upper_bound_function_additive_combinatorics_sieve
  exact (hf.sub (measurable_real_toNNReal.div_const _)).max (hf.div_const _)

theorem approx_le_density (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : upper_bound_function_additive_combinatorics_sieve k f μ ≤ f μ :=
  max_le tsub_le_self (NNReal.half_le_self _)

theorem op_k_zero_at_zero {k : ℕ} {f : ℝ → ℝ≥0} {μ : ℝ} (h : f μ = 0) : upper_bound_function_additive_combinatorics_sieve k f μ = 0 :=
  le_antisymm (h ▸ approx_le_density k f μ) bot_le

theorem pred_dom_of_le {p : ℕ} {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    measurable_bdd_above_on_Ico p γ :=
  ⟨hγ, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB μ⟩⟩

theorem measurable_p_norm {p : ℕ} (complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0}
    (hγ : Measurable γ) : Measurable (step_indicator_diff_orthogonal_pair_lattice_steps p γ) := by
  unfold step_indicator_diff_orthogonal_pair_lattice_steps
  rw [complex_structure_sq]
  exact hγ.indicator measurableSet_Ioo

theorem integrable_bounded_compact_support {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {l : ℝ} (gamma_locally_integrable : ∀ μ, (γ μ : ℝ) ≤ l)
    (hsupp : ∀ μ, γ μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) : Integrable fun μ => (γ μ : ℝ) := by
  have hon : IntegrableOn (fun μ => (γ μ : ℝ)) (Set.Icc 1 (2 * l)) := by
    refine Measure.integrableOn_of_bounded (M := l) (by simp) hγ.coe_nnreal_real.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using gamma_locally_integrable μ
  refine hon.integrable_of_forall_notMem_eq_zero fun μ hμ => ?_
  by_contra h
  exact hμ (hsupp μ fun h0 => h (by simp [h0]))

theorem integral_identity_op_k_p_norm {p : ℕ} (complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p = Set.Ioo 1 (p : ℝ)) (k : ℕ) {f : ℝ → ℝ≥0}
    (hf : Measurable f) {l : ℝ} (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l))
    (ring_equiv_mul_div_identity : 2 * l < p) :
    ∫ μ in Set.Ico (1 : ℝ) p, (2 * (upper_bound_function_additive_combinatorics_sieve k (step_indicator_diff_orthogonal_pair_lattice_steps p f) μ : ℝ) - step_indicator_diff_orthogonal_pair_lattice_steps p f μ) =
      2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) - ∫ μ, (f μ : ℝ) := by
  have hfi : Integrable fun μ => (f μ : ℝ) := integrable_bounded_compact_support hf hfl hsupp
  have explicit_5x5_matrix : Integrable fun μ => (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) :=
    integrable_bounded_compact_support (measurable_op_k k hf) (fun μ => le_trans (by exact_mod_cast approx_le_density k f μ) (hfl μ))
      fun μ h => hsupp μ fun h0 => h (op_k_zero_at_zero h0)
  calc ∫ μ in Set.Ico (1 : ℝ) p, (2 * (upper_bound_function_additive_combinatorics_sieve k (step_indicator_diff_orthogonal_pair_lattice_steps p f) μ : ℝ) - step_indicator_diff_orthogonal_pair_lattice_steps p f μ)
      = ∫ μ in Set.Ioo (1 : ℝ) p, (2 * (upper_bound_function_additive_combinatorics_sieve k (step_indicator_diff_orthogonal_pair_lattice_steps p f) μ : ℝ) - step_indicator_diff_orthogonal_pair_lattice_steps p f μ) :=
        setIntegral_congr_set Ioo_ae_eq_Ico.symm
    _ = ∫ μ in Set.Ioo (1 : ℝ) p, (2 * (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) - f μ) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
        simp only [step_indicator_diff_orthogonal_pair_lattice_steps, complex_structure_sq, indicator_commutes_with_op_k, Set.indicator_of_mem hμ]
    _ = ∫ μ in Set.Icc (1 : ℝ) p, (2 * (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) - f μ) := setIntegral_congr_set Ioo_ae_eq_Icc
    _ = ∫ μ, (2 * (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) - f μ) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hμ => ?_
        have h0 : f μ = 0 := by
          by_contra h
          obtain ⟨h1, h2⟩ := hsupp μ h
          exact hμ ⟨h1, by linarith⟩
        simp [h0, op_k_zero_at_zero h0]
    _ = 2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) - ∫ μ, (f μ : ℝ) := by
        rw [integral_sub (explicit_5x5_matrix.const_mul 2) hfi, integral_const_mul]

theorem p_norm_squared_bound {p : ℕ} (complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p = Set.Ioo 1 (p : ℝ)) {f : ℝ → ℝ≥0}
    (hf : Measurable f) {l : ℝ} (hl : 1 ≤ l) (hfl : ∀ μ, (f μ : ℝ) ≤ l)
    (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) :
    ∫ μ, (step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p ≤ 4 * l ^ 2 := by
  have hF : ∀ μ, (step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) ≤ f μ := fun μ => by
    unfold step_indicator_diff_orthogonal_pair_lattice_steps
    exact_mod_cast Set.indicator_le_self _ _ μ
  unfold inverse_measure_on_Ico
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hle : ∀ μ, (ENNReal.ofReal μ⁻¹).toReal • (step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) ^ 2 ≤
      (Set.Icc 1 (2 * l)).indicator (fun _ => l) μ := by
    intro μ
    by_cases h0 : f μ = 0
    · have : (step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) = 0 := le_antisymm (by simpa [h0] using hF μ) (NNReal.coe_nonneg _)
      rw [this]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_eq_mul, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => by linarith) μ
    · have hμ := hsupp μ h0
      rw [Set.indicator_of_mem hμ]
      have hμ1 : (1 : ℝ) ≤ μ := hμ.1
      have hμ0 : 0 < μ := by linarith
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 hμ0.le), smul_eq_mul]
      have h1 : (step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) ≤ μ := le_trans (hF μ) (hfμ μ hμ0.le)
      have h2 : (step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) ≤ l := le_trans (hF μ) (hfl μ)
      have h3 : 0 ≤ (step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) := NNReal.coe_nonneg _
      rw [inv_mul_le_iff₀ hμ0]
      nlinarith
  have hint : Integrable ((Set.Icc 1 (2 * l)).indicator fun _ => l)
      ((volume : Measure ℝ).restrict (Set.Ico 1 (p : ℝ))) := by
    refine (integrable_indicator_iff measurableSet_Icc).2 ?_
    refine Measure.integrableOn_of_bounded (M := l) ?_ aestronglyMeasurable_const ?_
    · exact ne_of_lt (lt_of_le_of_lt (Measure.restrict_apply_le _ _) (by simp))
    · exact Filter.Eventually.of_forall fun _ => by simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ l)]
  calc ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • (step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) ^ 2
      ≤ ∫ μ in Set.Ico (1 : ℝ) p, (Set.Icc 1 (2 * l)).indicator (fun _ => l) μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) hint
          (Filter.Eventually.of_forall hle)
    _ = ((volume : Measure ℝ).restrict (Set.Ico 1 (p : ℝ))).real (Set.Icc 1 (2 * l)) • l :=
        integral_indicator_const _ measurableSet_Icc
    _ ≤ (2 * l) * l := by
        rw [smul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have h1 : ((volume : Measure ℝ).restrict (Set.Ico 1 (p : ℝ))).real (Set.Icc 1 (2 * l)) ≤
            (volume : Measure ℝ).real (Set.Icc 1 (2 * l)) :=
          ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
        rw [Real.volume_real_Icc] at h1
        have : max (2 * l - 1) 0 ≤ 2 * l := max_le (by linarith) (by linarith)
        linarith
    _ ≤ 4 * l ^ 2 := by nlinarith

end additive_combinatorics_sieve
