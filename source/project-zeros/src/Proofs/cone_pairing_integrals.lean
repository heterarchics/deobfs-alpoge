module
public import Proofs.cone_existence_bound
public import Proofs.entropy_interval_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace spectral_character_approximation.global_zeta_properties.cone_pairing_integrals
open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def three_cone_family (n : ℕ) (σ lo hi : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • a
  | 1 => truncate_at_j n fun _ => lo
  | 2 => truncate_at_j n fun _ => hi

def single_cone_family (σ : ℝ≥0) (c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • c
  | 1 => 0
  | 2 => 0

def difference_cone_family (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • (a - c)
  | 1 => fun _ μ => min lo μ.toNNReal
  | 2 => fun _ μ => min hi μ.toNNReal

def three_term_weighted_sum (p n : ℕ) [Fact p.Prime] (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℝ
  | 0 => σ * (cross_sum_p_adic p n a a + cross_sum_p_adic p n c c)
  | 1 => lo * additive_combinatorics_sieve.Cone.top_val p n a
  | 2 => hi * additive_combinatorics_sieve.Cone.top_val p n c + ∑ m ∈ Finset.range n, ∫ μ in open_interval_one_to_p p, ((a m μ : ℝ) - c m μ) * μ ∂inverse_measure_on_Ico p

theorem cone_set_is_measurable : MeasurableSet (open_interval_one_to_p p) := by
  unfold open_interval_one_to_p
  exact measurableSet_Ioo

theorem mul_integrable {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (in_tsch_eval : ∀ μ, f μ ≤ F) (h_g_dominates : ∀ μ, g μ ≤ G) : Integrable (fun μ => (f μ : ℝ) * g μ) (inverse_measure_on_Ico p) := by
  haveI := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable ((F : ℝ) * G)
    (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast in_tsch_eval μ) (by exact_mod_cast h_g_dominates μ) (by positivity) (by positivity)

theorem integrable_sign_function {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (in_tsch_eval : ∀ μ, f μ ≤ F) (h_g_dominates : ∀ μ, g μ ≤ G) :
    Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ) (inverse_measure_on_Ico p) :=
  mul_integrable (hf.indicator cone_set_is_measurable) (hg.indicator cone_set_is_measurable)
    (fun μ => (Set.indicator_le_self _ _ μ).trans (in_tsch_eval μ)) (fun μ => (Set.indicator_le_self _ _ μ).trans (h_g_dominates μ))

theorem pairing_log_bound_cone_pairing_integrals {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0} (in_tsch_eval : ∀ μ, f μ ≤ F)
    (h_g_dominates : ∀ μ, g μ ≤ G) {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h : ∀ μ, (f μ : ℝ) * g μ ≤ (Set.Icc lo hi).indicator (fun _ => K) μ) :
    inner_product_module_map_teichmuller p f g ≤ K * Real.log (hi / lo) := by
  haveI := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite (p := p)
  unfold inner_product_module_map_teichmuller
  have hint : Integrable (fun μ => (Set.Icc lo hi).indicator (fun _ => K) μ) (inverse_measure_on_Ico p) :=
    (integrable_const K).indicator measurableSet_Icc
  calc ∫ μ, (f μ : ℝ) * g μ ∂inverse_measure_on_Ico p ≤ ∫ μ, (Set.Icc lo hi).indicator (fun _ => K) μ ∂inverse_measure_on_Ico p :=
        integral_mono (mul_integrable hf hg in_tsch_eval h_g_dominates) hint fun μ => h μ
    _ = (inverse_measure_on_Ico p).real (Set.Icc lo hi) * K := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ Real.log (hi / lo) * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg ((one_le_div hlo).2 hlh))
          (additive_combinatorics_sieve.galois_valuation_construction.entropy_bound_interval p hlo hlh)
    _ = K * Real.log (hi / lo) := mul_comm _ _

theorem log_ratio_at_most_one {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ 19 / 10 * lo) :
    Real.log (hi / lo) ≤ 1 := by
  have hpos : 0 < hi / lo := div_pos (hlo.trans_le hlh) hlo
  have h2 : hi / lo ≤ 2 := by
    rw [div_le_iff₀ hlo]
    linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

theorem bounded_function_integrable {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ μ, |f μ| ≤ C) : Integrable f (inverse_measure_on_Ico p) := by
  haveI := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun μ => by
    rw [Real.norm_eq_abs]; exact h μ)

theorem entropy_bound_by_log {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K)
    (hg1 : ∀ μ, g μ ≤ 1) {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hgs : ∀ μ, g μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) ≤ K := by
  have h_lo_nonneg_2 : (0 : ℝ) < lo := by have : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
                                          linarith
  have to_nnreal_mono : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
  have hcf : ∀ μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ ≤ K := fun μ => (Set.indicator_le_self _ _ μ).trans (hfK μ)
  have hcg : ∀ μ, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ ≤ 1 := fun μ => (Set.indicator_le_self _ _ μ).trans (hg1 μ)
  have h := pairing_log_bound_cone_pairing_integrals (p := p) (hf.indicator cone_set_is_measurable) (hg.indicator cone_set_is_measurable) hcf hcg
    (K := K) K.2 h_lo_nonneg_2 to_nnreal_mono (fun μ => by
      show (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ ≤ _
      by_cases h0 : g μ = 0
      · have : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ = 0 := by
          unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
          by_cases hμ : μ ∈ open_interval_one_to_p p
          · rw [Set.indicator_of_mem hμ, h0]
          · rw [Set.indicator_of_notMem hμ]
        rw [this, NNReal.coe_zero, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => K.2) μ
      · rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from hgs μ h0)]
        have e1 : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) ≤ K := by exact_mod_cast hcf μ
        have e2 : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ) ≤ 1 := by exact_mod_cast hcg μ
        calc (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ ≤ K * 1 :=
              mul_le_mul e1 e2 (by positivity) K.2
          _ = K := mul_one _)
  have hl := log_ratio_at_most_one h_lo_nonneg_2 to_nnreal_mono hhi
  calc inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) ≤ K * Real.log (hi / lo) := h
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hl K.2
    _ = K := mul_one _

section Pair

variable (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hac : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)

include ha hc hac in
theorem pairing_scaling_identity (σ : ℝ≥0) (m : ℕ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((σ • a + σ • c) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m)) +
                                         inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((σ • c) m + (σ • (a - c)) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) =
      σ * (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m))) := by
  obtain ⟨galois_orbit_integer_forms, h_sq_eq⟩ := ha.2.1
  obtain ⟨centralizer_extension, hBc⟩ := hc.2.1
  have upper_half_digit := ha.1 m
  have int_matrix_to_complex_matrix := hc.1 m
  have choice_2_aI1_n1_le_k0_2T : ∀ μ, (σ • a + σ • c) m μ ≤ σ * galois_orbit_integer_forms + σ * centralizer_extension := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (h_sq_eq m μ) zero_le) (mul_le_mul_of_nonneg_left (hBc m μ) zero_le)
  have choice_a_n1_bound : ∀ μ, ((σ • c) m + (σ • (a - c)) m) μ ≤ σ * centralizer_extension + σ * galois_orbit_integer_forms := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (hBc m μ) zero_le) (mul_le_mul_of_nonneg_left (tsub_le_self.trans (h_sq_eq m μ)) zero_le)
  have i_two_ge_one : Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((σ • a + σ • c) m) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m) μ) (inverse_measure_on_Ico p) :=
    integrable_sign_function (p := p) ((upper_half_digit.const_smul σ).add (int_matrix_to_complex_matrix.const_smul σ)) int_matrix_to_complex_matrix choice_2_aI1_n1_le_k0_2T (hBc m)
  have alpha_plus_three_le_two_pow_i_two : Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((σ • c) m + (σ • (a - c)) m) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m) μ)
      (inverse_measure_on_Ico p) :=
    integrable_sign_function (p := p) ((int_matrix_to_complex_matrix.const_smul σ).add ((upper_half_digit.sub int_matrix_to_complex_matrix).const_smul σ)) (upper_half_digit.sub int_matrix_to_complex_matrix) choice_a_n1_bound
    (fun μ => tsub_le_self.trans (h_sq_eq m μ))
  have index_type_d_lower_bound_one := integrable_sign_function (p := p) upper_half_digit upper_half_digit (h_sq_eq m) (h_sq_eq m)
  have k_times_index_type_d_bounded_by := integrable_sign_function (p := p) int_matrix_to_complex_matrix int_matrix_to_complex_matrix (hBc m) (hBc m)
  unfold inner_product_module_map_teichmuller
  rw [← integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two, ← integral_add index_type_d_lower_bound_one k_times_index_type_d_bounded_by, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · have hca := (hac m μ hμ).1
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hca]
    ring
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem lower_bound_integral_identity {lo : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ) (m : ℕ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun _ => lo)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m)) +
                                         inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => min lo μ.toNNReal)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) =
      lo * integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m)) := by
  obtain ⟨galois_orbit_integer_forms, h_sq_eq⟩ := ha.2.1
  obtain ⟨centralizer_extension, hBc⟩ := hc.2.1
  have upper_half_digit := ha.1 m
  have int_matrix_to_complex_matrix := hc.1 m
  have i_two_ge_one := integrable_sign_function (p := p) (measurable_const (a := lo)) int_matrix_to_complex_matrix (fun _ => le_rfl) (hBc m)
  have alpha_plus_three_le_two_pow_i_two := integrable_sign_function (p := p) (measurable_const.min measurable_real_toNNReal) (upper_half_digit.sub int_matrix_to_complex_matrix)
    (fun μ => min_le_left lo μ.toNNReal) (fun μ => tsub_le_self.trans (h_sq_eq m μ))
  unfold inner_product_module_map_teichmuller integral_single
  rw [← integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · have hca := (hac m μ hμ).1
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := le_trans lo.2 h1
      have exists_orthogonal_nilpotent_element : min lo μ.toNNReal = lo := min_eq_left ((Real.le_toNNReal_iff_coe_le hμ0).2 h1)
      rw [exists_orthogonal_nilpotent_element, NNReal.coe_sub hca]
      ring
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem upper_bound_integral_identity {hi : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → μ ≤ hi) (m : ℕ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun _ => hi)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m)) +
                                         inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => min hi μ.toNNReal)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) =
      hi * integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m)) + ∫ μ in open_interval_one_to_p p, ((a m μ : ℝ) - c m μ) * μ ∂inverse_measure_on_Ico p := by
  obtain ⟨galois_orbit_integer_forms, h_sq_eq⟩ := ha.2.1
  obtain ⟨centralizer_extension, hBc⟩ := hc.2.1
  have upper_half_digit := ha.1 m
  have int_matrix_to_complex_matrix := hc.1 m
  have i_two_ge_one := integrable_sign_function (p := p) (measurable_const (a := hi)) int_matrix_to_complex_matrix (fun _ => le_rfl) (hBc m)
  have alpha_plus_three_le_two_pow_i_two := integrable_sign_function (p := p) (measurable_const.min measurable_real_toNNReal) (upper_half_digit.sub int_matrix_to_complex_matrix)
    (fun μ => min_le_left hi μ.toNNReal) (fun μ => tsub_le_self.trans (h_sq_eq m μ))
  have index_type_d_lower_bound_one : Integrable (fun μ => (hi : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c m) μ) (inverse_measure_on_Ico p) :=
    (bounded_function_integrable (int_matrix_to_complex_matrix.indicator cone_set_is_measurable).coe_nnreal_real centralizer_extension fun μ => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast (Set.indicator_le_self _ _ μ).trans (hBc m μ)).const_mul _
  have k_times_index_type_d_bounded_by : Integrable ((open_interval_one_to_p p).indicator fun μ => ((a m μ : ℝ) - c m μ) * μ) (inverse_measure_on_Ico p) := by
    refine bounded_function_integrable ((((upper_half_digit.coe_nnreal_real).sub int_matrix_to_complex_matrix.coe_nnreal_real).mul measurable_id).indicator
      cone_set_is_measurable) ((galois_orbit_integer_forms + centralizer_extension) * p) fun μ => ?_
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · rw [Set.indicator_of_mem hμ, abs_mul]
      have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold open_interval_one_to_p at h
        exact h
      have e1 : |(a m μ : ℝ) - c m μ| ≤ galois_orbit_integer_forms + centralizer_extension := by
        rw [abs_le]
        have := h_sq_eq m μ
        have := hBc m μ
        constructor <;> push_cast <;> nlinarith [NNReal.coe_nonneg (a m μ), NNReal.coe_nonneg (c m μ),
          (show (a m μ : ℝ) ≤ galois_orbit_integer_forms by exact_mod_cast h_sq_eq m μ), (show (c m μ : ℝ) ≤ centralizer_extension by exact_mod_cast hBc m μ)]
      have e2 : |μ| ≤ p := by
        rw [abs_of_pos (by linarith [hμ'.1])]
        linarith [hμ'.2]
      exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  rw [← integral_indicator cone_set_is_measurable]
  unfold inner_product_module_map_teichmuller integral_single
  rw [← integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two, ← integral_const_mul, ← integral_add index_type_d_lower_bound_one k_times_index_type_d_bounded_by]
  congr 1
  funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · have hca := (hac m μ hμ).1
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold open_interval_one_to_p at h
        exact h
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
      have exists_orthogonal_nilpotent_element : min hi μ.toNNReal = μ.toNNReal := min_eq_right ((Real.toNNReal_le_iff_le_coe).2 h1)
      rw [exists_orthogonal_nilpotent_element, NNReal.coe_sub hca, Real.coe_toNNReal _ hμ0]
      ring
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]

end Pair

section Clause

variable (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hac : ∀ m, ∀ μ ∈ open_interval_one_to_p p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
  (imaginary_part_inequality : ∀ m μ, a m μ ≤ 1) {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
  (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)

include ha hc imaginary_part_inequality hlo hlh hhi hsupp in
theorem integral_bound_with_cone_error {f : ℝ → ℝ≥0} (hf : Measurable f) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K) (m : ℕ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) ≤ K :=
  entropy_bound_by_log (p := p) hf ((ha.1 m).sub (hc.1 m)) hfK (fun μ => tsub_le_self.trans (imaginary_part_inequality m μ)) hlo hlh hhi
    (fun μ h => hsupp m μ fun h0 => h (by show a m μ - c m μ = 0; rw [h0, zero_tsub]))

include ha hc imaginary_part_inequality hlo hlh hhi hsupp in
theorem self_inequality : cross_sum_p_adic p n (a - c) (a - c) ≤ n := by
  unfold cross_sum_p_adic
  calc ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((a - c) i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((a - c) i))
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h := integral_bound_with_cone_error (p := p) ha hc imaginary_part_inequality hlo hlh hhi hsupp ((ha.1 i).sub (hc.1 i)) (K := 1)
            (fun μ => tsub_le_self.trans (imaginary_part_inequality i μ)) i
          rw [NNReal.coe_one] at h
          exact h
    _ = n := by simp

include ha hc in
theorem interpolation_function_measurable (j : Fin 3) (m : ℕ) : Measurable (difference_cone_family σ lo hi a c j m) := by
  fin_cases j
  · exact ((ha.1 m).sub (hc.1 m)).const_smul σ
  · exact measurable_const.min measurable_real_toNNReal
  · exact measurable_const.min measurable_real_toNNReal

include imaginary_part_inequality hσ hlh in
theorem cost_function_difference_bound (j : Fin 3) (m : ℕ) (μ : ℝ) : difference_cone_family σ lo hi a c j m μ ≤ hi := by
  fin_cases j
  · show σ * (a m μ - c m μ) ≤ hi
    exact (mul_le_of_le_one_right zero_le (tsub_le_self.trans (imaginary_part_inequality m μ))).trans (hσ.trans hlh)
  · exact (min_le_left _ _).trans hlh
  · exact min_le_left _ _

include ha hc imaginary_part_inequality hσ hlo hlh hhi hsupp in
theorem sum_interpolation_integral_bounded (j : Fin 3) :
    ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_cone_family σ lo hi a c j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) ≤ n * hi := by
  calc ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_cone_family σ lo hi a c j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m))
        ≤ ∑ _m ∈ Finset.range n, (hi : ℝ) := Finset.sum_le_sum fun m _ =>
          integral_bound_with_cone_error (p := p) ha hc imaginary_part_inequality hlo hlh hhi hsupp (interpolation_function_measurable ha hc j m) (cost_function_difference_bound imaginary_part_inequality hσ hlh j m) m
    _ = n * hi := by simp

include ha hc hac hsupp in
theorem decomposition_of_cone_pairing_integrals (j : Fin 3) :
    cross_sum_p_adic p n (three_cone_family n σ lo hi a j + single_cone_family σ c j) c +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (single_cone_family σ c j m + difference_cone_family σ lo hi a c j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) =
      three_term_weighted_sum p n σ lo hi a c j := by
  fin_cases j
  · show cross_sum_p_adic p n (σ • a + σ • c) c +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((σ • c) m + (σ • (a - c)) m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) =
      σ * (cross_sum_p_adic p n a a + cross_sum_p_adic p n c c)
    unfold cross_sum_p_adic
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => pairing_scaling_identity ha hc hac σ m
  · show cross_sum_p_adic p n (truncate_at_j n (fun _ => lo) + 0) c +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m))
          (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) = lo * additive_combinatorics_sieve.Cone.top_val p n a
    unfold cross_sum_p_adic additive_combinatorics_sieve.Cone.top_val
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (truncate_at_j n (fun _ => lo) + 0) m = fun _ => lo := by
      funext μ
      simp [truncate_at_j, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m = fun μ : ℝ => min lo μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact lower_bound_integral_identity ha hc hac (fun m μ h => (hsupp m μ h).1) m
  · show cross_sum_p_adic p n (truncate_at_j n (fun _ => hi) + 0) c +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m))
          (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) =
      hi * additive_combinatorics_sieve.Cone.top_val p n c + ∑ m ∈ Finset.range n, ∫ μ in open_interval_one_to_p p, ((a m μ : ℝ) - c m μ) * μ ∂inverse_measure_on_Ico p
    unfold cross_sum_p_adic additive_combinatorics_sieve.Cone.top_val
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (truncate_at_j n (fun _ => hi) + 0) m = fun _ => hi := by
      funext μ
      simp [truncate_at_j, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m = fun μ : ℝ => min hi μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact upper_bound_integral_identity ha hc hac (fun m μ h => (hsupp m μ h).2) m

include ha hc hac imaginary_part_inequality hσ hlo hlh hhi hsupp in
theorem approximation_inequality (j : Fin 3) {ε : ℝ} (hε : 0 ≤ ε) :
    three_term_weighted_sum p n σ lo hi a c j - ε * (n * hi) ≤
      cross_sum_p_adic p n (three_cone_family n σ lo hi a j + single_cone_family σ c j) c +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (single_cone_family σ c j m + difference_cone_family σ lo hi a c j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) -
        ε * ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_cone_family σ lo hi a c j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a m - c m)) := by
  rw [decomposition_of_cone_pairing_integrals ha hc hac hsupp j]
  linarith [mul_le_mul_of_nonneg_left (sum_interpolation_integral_bounded ha hc imaginary_part_inequality hσ hlo hlh hhi hsupp (p := p) j) hε]

end Clause

end spectral_character_approximation.global_zeta_properties.cone_pairing_integrals
