module
public import Proofs.cone_variance_bound
public import Proofs.cone_entropy_evaluation
public import Proofs.cone_relation_decomposition
public import Proofs.teichmuller_cone_decomposition
public import Proofs.independence_factorization
public import Proofs.uniform_random_var_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_convolution_energy
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : product_finite_type → ZMod (p ^ n)} {a c : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

omit [W.IsDense] in
theorem cone_measure_le_p (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (μ : ℝ) : combined_subspace U μ ≤ p := by
  by_cases hμ : μ ∈ U
  · have h := hUI hμ
    rw [hW.1 p] at h
    simp only [combined_subspace, Set.indicator_of_mem hμ]
    rw [Real.toNNReal_le_iff_le_coe]
    simpa using h.2.le
  · simp [combined_subspace, Set.indicator_of_notMem hμ]

omit [W.IsDense] in
theorem cone_measure_is_fejer_kernel_sequence (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {j : ℕ}
    (hj : j ≤ n) : decreasing_truncated_sequence_prop n (truncate_at_j j (combined_subspace U)) := by
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold truncate_at_j; split_ifs
    · exact measurable_real_toNNReal.indicator hU
    · exact measurable_const
  · unfold truncate_at_j; split_ifs
    · exact cone_measure_le_p hW hUI μ
    · exact zero_le
  · unfold truncate_at_j; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold truncate_at_j; rw [if_neg (by omega)]

omit [W.IsDense] in
theorem cone_subtract_upper_shift_preserves_sequence (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    (ha : decreasing_truncated_sequence_prop n a) (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (norm_bound_hypothesis : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    decreasing_truncated_sequence_prop n (fun i μ => a i μ - θ * truncate_at_j (m + 1) (combined_subspace U) i μ) := by
  have hb := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m + 1) (by omega)
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [truncate_at_j]
    by_cases hμ : μ ∈ U
    · have hg : combined_subspace U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m + 1
      · rw [if_pos h1, if_pos (by omega : i < m + 1)]
        exact tsub_le_tsub_right (ha.2.2.1 i μ) _
      · by_cases h2 : i < m + 1
        · have hasFDeriv_im_of_hasDerivAt : i = m := by omega
          subst hasFDeriv_im_of_hasDerivAt
          rw [if_neg h1, if_pos h2,   Pi.zero_apply, mul_zero, tsub_zero, hg]
          exact (hac i μ (hUI hμ)).2.trans
            (le_tsub_of_add_le_left   ((le_tsub_iff_right (hac i μ (hUI hμ)).1).mp (norm_bound_hypothesis μ hμ)))
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact ha.2.2.1 i μ
    · have hg : combined_subspace U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact ha.2.2.1 i μ
  · funext μ
    simp [ha.2.2.2 i hi]

omit [W.IsDense] in
theorem cone_subtract_lower_shift_preserves_sequence (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    (hc : decreasing_truncated_sequence_prop n c) (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (norm_bound_hypothesis : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    decreasing_truncated_sequence_prop n (fun i μ => c i μ - θ * truncate_at_j m (combined_subspace U) i μ) := by
  have hb := cone_measure_is_fejer_kernel_sequence (n := n) hW hU hUI (j := m) (by omega)
  obtain ⟨B, hB⟩ := hc.2.1
  refine ⟨fun i => (hc.1 i).sub (measurable_const.mul (hb.1 i)), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩,
    fun i μ => ?_, fun i hi => ?_⟩
  · simp only [truncate_at_j]
    by_cases hμ : μ ∈ U
    · have hg : combined_subspace U μ = μ.toNNReal := Set.indicator_of_mem hμ _
      by_cases h1 : i + 1 < m
      · rw [if_pos h1, if_pos (by omega : i < m)]
        exact tsub_le_tsub_right (hc.2.2.1 i μ) _
      · by_cases h2 : i < m
        · have hasFDeriv_im_of_hasDerivAt : i + 1 = m := by omega
          rw [if_neg h1, if_pos h2, Pi.zero_apply, mul_zero, tsub_zero, hg]
          have h3 := (hac m μ (hUI hμ)).1
          have h4 := (hac i μ (hUI hμ)).2
          rw [hasFDeriv_im_of_hasDerivAt] at h4
          have h5 : c m μ ≤ a m μ - θ     * μ.toNNReal :=
            le_tsub_of_add_le_left ((le_tsub_iff_right h3).mp (norm_bound_hypothesis μ hμ))
          rw [hasFDeriv_im_of_hasDerivAt]
          exact h5.trans (tsub_le_tsub_right h4 _)
        · rw [if_neg h1, if_neg h2]
          simp only [Pi.zero_apply, mul_zero, tsub_zero]
          exact hc.2.2.1 i μ
    · have hg : combined_subspace U μ = 0 := Set.indicator_of_notMem hμ _
      split_ifs <;> simp only [hg, Pi.zero_apply, mul_zero, tsub_zero] <;> exact hc.2.2.1 i μ
  · funext μ
    simp [hc.2.2.2 i hi]

omit [W.IsDense] in
theorem cone_scaling_idempotent {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (t : ℝ≥0) : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (t • combined_subspace U) = t • combined_subspace U := by
  funext μ
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
  · have hμU : μ ∉ U := fun h => hμ (hUI h)
    simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, combined_subspace, Set.indicator_of_notMem hμU]

omit [W.IsDense] in
theorem cone_inner_product_of_scaled_measures {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) (t t' : ℝ≥0) :
    l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (t • combined_subspace U)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (t' • combined_subspace U)) = ((t : ℝ) - t') ^ 2 * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  rw [cone_scaling_idempotent hUI, cone_scaling_idempotent hUI]
  unfold l2_distance_squared inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem cone_pairing_upper_shift_squared {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) :
    defect_log p n (cone_split_complement U m ε) (truncate_at_j (m + 1) (combined_subspace U)) = (ε : ℝ) ^ 2 * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  unfold defect_log
  rw [Finset.sum_eq_single m]
  · have h1 : cone_split_complement U m ε m = (1 - ε) • combined_subspace U := by simp [cone_split_complement]
    have h2 : truncate_at_j (m + 1) (combined_subspace U) m = (1 : ℝ≥0) •  combined_subspace U := by simp [truncate_at_j]
    rw [h1, h2, cone_inner_product_of_scaled_measures hUI, NNReal.coe_sub hε]
    push_cast
    ring
  · intro i _ hi
    have h : cone_split_complement U m ε i = truncate_at_j (m + 1) (combined_subspace U) i := by
      simp only [cone_split_complement, truncate_at_j]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold l2_distance_squared
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem cone_pairing_lower_shift_squared {U : Set ℝ} (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n) (ε : ℝ≥0) :
    defect_log p n (cone_split_remainder U m ε) (truncate_at_j m (combined_subspace U)) = (ε : ℝ) ^ 2 * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  unfold defect_log
  rw [Finset.sum_eq_single m]
  · have h1 : cone_split_remainder U m ε m = ε • combined_subspace U := by simp [cone_split_remainder]
    have h2 : truncate_at_j m (combined_subspace U) m = (0 : ℝ≥0) •  combined_subspace U := by simp [truncate_at_j]
    rw [h1, h2, cone_inner_product_of_scaled_measures hUI]
    push_cast
    ring
  · intro i _ hi
    have h : cone_split_remainder U m ε i = truncate_at_j m (combined_subspace U) i := by
      simp only [cone_split_remainder, truncate_at_j]
      split_ifs <;> first | rfl | omega
    rw [h]
    unfold l2_distance_squared
    simp
  · intro h
    exact absurd (Finset.mem_range.mpr hm) h

omit [W.IsDense] in
theorem cone_upper_shift_is_fejer_kernel_sequence (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ}
    (hm : m < n) (ε : ℝ≥0) : decreasing_truncated_sequence_prop n (cone_split_complement U m ε) := by
  have hg : Measurable (combined_subspace U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, (1 - ε) * combined_subspace U μ ≤ combined_subspace U μ := fun μ =>
    (mul_le_mul_of_nonneg_right tsub_le_self zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold cone_split_complement; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold cone_split_complement; split_ifs
    · exact cone_measure_le_p hW hUI μ
    · exact (hle μ).trans (cone_measure_le_p hW hUI μ)
    · exact zero_le
  · unfold cone_split_complement
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold cone_split_complement; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem cone_lower_shift_is_fejer_kernel_sequence (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ}
    (hm : m < n) {ε : ℝ≥0} (hε : ε ≤ 1) : decreasing_truncated_sequence_prop n (cone_split_remainder U m ε) := by
  have hg : Measurable (combined_subspace U) := measurable_real_toNNReal.indicator hU
  have hle : ∀ μ, ε * combined_subspace U μ ≤ combined_subspace U μ := fun μ =>
    (mul_le_mul_of_nonneg_right hε zero_le).trans_eq (one_mul _)
  refine ⟨fun i => ?_, ⟨p, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold cone_split_remainder; split_ifs
    · exact hg
    · exact hg.const_smul _
    · exact measurable_const
  · unfold cone_split_remainder; split_ifs
    · exact cone_measure_le_p hW hUI μ
    · exact (hle μ).trans (cone_measure_le_p hW hUI μ)
    · exact zero_le
  · unfold cone_split_remainder
    split_ifs <;> (try simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]) <;>
      first | exact le_rfl | exact zero_le | exact hle μ | omega
  · unfold cone_split_remainder; rw [if_neg (by omega), if_neg (by omega)]

omit [W.IsDense] in
theorem cone_of_bounded_function_is_valid (hW : prime_interval_and_condition_prop) {f : ℝ → ℝ≥0} (hf : Measurable f) {B : ℝ≥0} (hB : ∀ μ, f μ ≤ B) :
    measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) := by
  have complex_structure_sq : MeasurableSet (open_interval_one_to_p p) := by rw [hW.1 p]; exact measurableSet_Ioo
  refine ⟨hf.indicator complex_structure_sq, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ open_interval_one_to_p p
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]; exact hB μ
  · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]; exact zero_le

omit [W.IsDense] in
theorem cone_inner_product_scaling_right (f g : ℝ → ℝ≥0) (t : ℝ≥0) : inner_product_module_map_teichmuller p f (t • g) = t * inner_product_module_map_teichmuller p f g := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

omit [W.IsDense] in
theorem cone_dist_zero_right (f : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p f 0 = 0 := by
  unfold inner_product_module_map_teichmuller; simp

omit [W.IsDense] in
theorem at_zero_is_zero_cone_convolution_energy : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p 0 = 0 := by
  funext μ; simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]

omit [W.IsDense] in
theorem cone_dist_symm (f g : ℝ → ℝ≥0) : inner_product_module_map_teichmuller p f g = inner_product_module_map_teichmuller p g f := by
  unfold inner_product_module_map_teichmuller; congr 1; funext μ; ring

omit [W.IsDense] in
theorem cone_dist_decomposition_identity (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) {m : ℕ} (hm : m < n)
    (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) (hac : ∀ i, ∀ μ ∈ open_interval_one_to_p p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ)
    (norm_bound_hypothesis : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) (i : ℕ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((fun μ => a i μ - θ * truncate_at_j (m + 1) (combined_subspace U) i μ) + fun μ => c i μ - θ * truncate_at_j m (combined_subspace U) i μ))
                                         (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncate_at_j m (combined_subspace U) i)) +
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((fun μ => a i μ - θ * truncate_at_j (m + 1) (combined_subspace U) i μ) ⊓ fun μ => c i μ - θ * truncate_at_j m (combined_subspace U) i μ))
        (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncate_at_j (m + 1) (combined_subspace U) i - truncate_at_j m (combined_subspace U) i)) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncate_at_j m (combined_subspace U) i)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (truncate_at_j (m + 1) (combined_subspace U) i)) -
        (if i < m then 2 * θ * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) else 0) := by
  classical
  have hcg : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (combined_subspace U) = combined_subspace U := by simpa using cone_scaling_idempotent hUI (1 : ℝ≥0)
  have hg0 : ∀ μ, μ ∉ U → combined_subspace U μ = 0 := fun μ h => Set.indicator_of_notMem h _
  have hgU : ∀ μ, μ ∈ U → combined_subspace U μ = μ.toNNReal := fun μ h => Set.indicator_of_mem h _
  have hanti : ∀ μ, Antitone fun k => a k μ := fun μ => antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  have h_induction_result : measurable_bdd_above_on_Ico p (combined_subspace U) := ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact cone_measure_le_p hW hUI μ⟩⟩
  obtain ⟨galois_orbit_integer_forms, h_sq_eq⟩ := ha.2.1
  obtain ⟨centralizer_extension, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have he : truncate_at_j m (combined_subspace U) i = combined_subspace U := by simp [truncate_at_j, h]
    have hb : truncate_at_j (m + 1) (combined_subspace U) i = combined_subspace U := by simp [truncate_at_j, show i < m + 1 by omega]
    rw [he, hb, tsub_self, at_zero_is_zero_cone_convolution_energy, cone_dist_zero_right,             add_zero, if_pos h, hcg]
    rw [cone_dist_symm _ (combined_subspace U), cone_dist_symm _ (combined_subspace U),    cone_dist_symm _ (combined_subspace U)]
    have hsum : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i) + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i) =
        additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((fun μ => a i μ - θ * combined_subspace U μ) + fun μ => c i μ - θ * combined_subspace U μ) + (2 * θ) • combined_subspace U := by
      funext μ
      by_cases hμ : μ ∈ open_interval_one_to_p p
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
        have h1 : θ * combined_subspace U μ ≤ a i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]; exact (norm_bound_hypothesis μ hμU).trans  (tsub_le_self.trans (hanti μ (by omega)))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        have h2 : θ * combined_subspace U μ ≤ c i μ := by
          by_cases hμU : μ ∈ U
          · rw [hgU μ hμU]
            exact (norm_bound_hypothesis μ hμU).trans (tsub_le_self.trans ((hanti μ (by omega : i + 1 ≤ m)).trans (hac i μ hμ).2))
          · rw [hg0 μ hμU, mul_zero]; exact zero_le
        rw [two_mul, add_mul, add_add_add_comm, tsub_add_cancel_of_le h1, tsub_add_cancel_of_le h2]
      · have hμU : μ ∉ U := fun h' => hμ (hUI h')
        simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, hg0 μ hμU]
    have hca : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (a i)) := cone_of_bounded_function_is_valid hW (ha.1 i) (h_sq_eq i)
    have hcc : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) := cone_of_bounded_function_is_valid hW (hc.1 i) (hBc i)
    have hX : measurable_bdd_above_on_Ico p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((fun μ => a i μ - θ * combined_subspace U μ) + fun μ => c i μ - θ * combined_subspace U μ)) :=
      cone_of_bounded_function_is_valid hW (((ha.1 i).sub (measurable_const.mul    h_induction_result.1)).add ((hc.1 i).sub (measurable_const.mul h_induction_result.1)))
        (B := galois_orbit_integer_forms + centralizer_extension) fun μ => add_le_add (tsub_le_self.trans (h_sq_eq i μ)) (tsub_le_self.trans (hBc i μ))
    have e1 := p_functional_additive_in_second_arg hca hcc h_induction_result
    rw [hsum, p_functional_additive_in_second_arg hX (h_induction_result.smul _) h_induction_result, cone_inner_product_scaling_right] at e1
    push_cast at e1
    linarith
  · subst h
    have he : truncate_at_j i (combined_subspace U) i = 0 := by simp [truncate_at_j]
    have hb : truncate_at_j (i + 1) (combined_subspace U) i = combined_subspace U := by simp [truncate_at_j]
    rw [he, hb, tsub_zero, at_zero_is_zero_cone_convolution_energy, cone_dist_zero_right, cone_dist_zero_right, zero_add, zero_add, if_neg (lt_irrefl i),
      sub_zero, hcg]
    congr 1
    funext μ
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [Pi.inf_apply, Pi.zero_apply, mul_zero, tsub_zero, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      apply min_eq_right
      by_cases hμU : μ ∈ U
      · rw [hgU μ hμU]
        exact le_tsub_of_add_le_left ((le_tsub_iff_right (hac i μ hμ).1).mp (norm_bound_hypothesis μ hμU))
      · rw [hg0 μ hμU, mul_zero, tsub_zero]; exact (hac i μ hμ).1
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ]
  · have he : truncate_at_j m (combined_subspace U) i = 0 := by simp [truncate_at_j, show ¬ i < m by omega]
    have hb : truncate_at_j (m + 1) (combined_subspace U) i = 0 := by simp [truncate_at_j, show ¬ i < m + 1 by omega]
    rw [he, hb, if_neg (by omega)]
    simp [at_zero_is_zero_cone_convolution_energy, cone_dist_zero_right]

end additive_combinatorics_sieve.Cone.cone_convolution_energy
