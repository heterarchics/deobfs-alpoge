module
public import Proofs.cone_partition_bounds
public import Proofs.indicator_closure_inner_product

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {n : ℕ}
  {E₁ E₂ : saturation_set → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

omit [Fact p.Prime] in
private theorem measure_is_finite_cone_partition_and_integral_bounds : IsFiniteMeasure (inverse_measure_on_Ico p) := by
  constructor
  unfold inverse_measure_on_Ico
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]


private theorem single_scale_energy_bound (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)}
    (hF : cone_relation E₁ E₂ v L L') :
    inner_product_of_Z_up p n (a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (indicator_nnreal_module_map_teichmuller U) ≤
      fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L')) (cone_normalized_average S n N' U m E₁ E₂) := by
  have hb : decreasing_truncated_sequence_prop n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) := measurable_set_condition_cone_partition_and_integral_bounds hW hU hUI (by omega)
  have he : decreasing_truncated_sequence_prop n (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) := measurable_set_condition_cone_partition_and_integral_bounds hW hU hUI hm.le
  have hint : ∀ j, ∀ μ ∈ support_interval p, truncate_at_j m (indicator_nnreal_module_map_teichmuller U) j μ ≤ truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) j μ ∧
      truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) (j + 1) μ ≤ truncate_at_j m (indicator_nnreal_module_map_teichmuller U) j μ := by
    intro j μ _
    simp only [truncate_at_j]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  have hsum : ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a j ⊓ c j))
      (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) j - truncate_at_j m (indicator_nnreal_module_map_teichmuller U) j)) =
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (indicator_nnreal_module_map_teichmuller U) := by
    rw [Finset.sum_eq_single m]
    · simp [truncate_at_j, cone_coefficient_and_variance_identities.closure_of_indicator hUI]
    · intro j _ hj
      have h0 : truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) j - truncate_at_j m (indicator_nnreal_module_map_teichmuller U) j = 0 := by
        simp only [truncate_at_j]
        split_ifs <;> first | exact tsub_self _ | (exfalso; omega)
      rw [h0]
      simp [inner_product_module_map_teichmuller, additive_combinatorics_sieve.predicate_monotone_in_radius_v2]
    · intro h
      exact absurd (Finset.mem_range.2 hm) h
  have hg := cone_sum_bound_by_norm S hW hU hUI hm hN' hE (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L')
  have hl : ∀ w ∈ N', inner_product_of_Z_up p n (a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (indicator_nnreal_module_map_teichmuller U) ≤
      fin_sum_inclusion (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L') (cone_construction_cone_evaluation_decomposition_2 S n (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) E₁ E₂ w) := by
    intro w _
    have h := cone_sup_lower_bound_general S ha hc hb he hint hE hF w
    rwa [hsum] at h
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc0 : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
  have hk : (N'.card : ℝ)⁻¹ * N'.card = 1 := inv_mul_cancel₀ hc0.ne'
  calc inner_product_of_Z_up p n (a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (indicator_nnreal_module_map_teichmuller U)
      = (N'.card : ℝ)⁻¹ * (N'.card * (inner_product_of_Z_up p n (a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (indicator_nnreal_module_map_teichmuller U))) := by
        rw [← mul_assoc, hk, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ _ := hg

private theorem multi_scale_energy_bound (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : proper_analytic_action_data (pair_height_add E₁ E₂)) (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (h_chi_mul_2 : ∀ i, MeasurableSet (U i)) (pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = support_interval p) (hUI : ∀ i, U i ⊆ support_interval p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {v : OnePoint (ZMod p)} {L L' : saturation_set → ZMod (p ^ n)}
    (hF : cone_relation E₁ E₂ v L L') :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (infimum_ratio_def n U A C q.1 q.2 : ℝ) *
        (inner_product_of_Z_up p n (a + c) (truncate_at_j q.1 (indicator_nnreal_module_map_teichmuller (U q.2))) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a q.1 ⊓ c q.1)) (indicator_nnreal_module_map_teichmuller (U q.2))) +
      inner_product_of_Z_up p n (a + c) (corrected_coefficient_def n U A C) ≤
    fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L')) (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂) := by
  have hφ := cone_measure_construction hC h_chi_mul_2 pairwise_disjoint_x hpos hUc hAC
  unfold cone_construction_cone_partition_and_integral_bounds cone_measure_def
  refine le_trans ?_ (additive_pairing _ _ _)
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (pairing_finset_sum _ _ _)
    refine Finset.sum_le_sum fun q hq => ?_
    rw [inner_smul_right_normed_cone_structure]
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    exact mul_le_mul_of_nonneg_left (single_scale_energy_bound S hW hN' hE (h_chi_mul_2 q.2) (hUI q.2) hm ha hc hF) (NNReal.coe_nonneg _)
  · rw [martingale_type_via_monotone_linear_growth.frame_distance_equality]
    have h := cone_sup_lower_bound_general S ha hc hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m))
        (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (corrected_coefficient_def n U A C m - corrected_coefficient_def n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [inner_product_module_map_teichmuller, additive_combinatorics_sieve.predicate_monotone_in_radius_v2]
    linarith

omit [Fact p.Prime] in
private theorem ae_lt_p_under_measure : ∀ᵐ μ : ℝ ∂(inverse_measure_on_Ico p), μ < (p : ℝ) := by
  unfold inverse_measure_on_Ico
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ using hμ.2

omit [Fact p.Prime] in
private theorem integrable_product_bounded_cone_partition_and_integral_bounds {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ : ℝ, μ < (p : ℝ) → g μ ≤ B') : Integrable (fun μ => (f μ : ℝ) * g μ) (inverse_measure_on_Ico p) := by
  have := measure_is_finite_cone_partition_and_integral_bounds (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable (B * B') ?_
  filter_upwards [ae_lt_p_under_measure (p := p)] with μ hμ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast hfB μ) (by exact_mod_cast hgB μ hμ) (by positivity) (by positivity)

private theorem integral_finite_sum_cone_partition_and_integral_bounds {κ : Type} (s : Finset κ) (F : ℝ → ℝ≥0) (w : κ → ℝ≥0) (g : κ → ℝ → ℝ≥0)
    (hi : ∀ k ∈ s, Integrable (fun μ => (F μ : ℝ) * g k μ) (inverse_measure_on_Ico p)) :
    inner_product_module_map_teichmuller p F (fun μ => ∑ k ∈ s, w k * g k μ) = ∑ k ∈ s, (w k : ℝ) * inner_product_module_map_teichmuller p F (g k) := by
  unfold inner_product_module_map_teichmuller
  simp only [NNReal.coe_sum, NNReal.coe_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun k hk => ((hi k hk).const_mul (w k : ℝ)).congr
    (Filter.Eventually.of_forall fun μ => by dsimp only; ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

private theorem integral_additivity_cone_partition_and_integral_bounds_3 (F g h : ℝ → ℝ≥0) (hg : Integrable (fun μ => (F μ : ℝ) * g μ) (inverse_measure_on_Ico p))
    (hh : Integrable (fun μ => (F μ : ℝ) * h μ) (inverse_measure_on_Ico p)) :
    inner_product_module_map_teichmuller p F (fun μ => g μ + h μ) = inner_product_module_map_teichmuller p F g + inner_product_module_map_teichmuller p F h := by
  unfold inner_product_module_map_teichmuller
  simp only [NNReal.coe_add, mul_add]
  exact integral_add hg hh

omit [Fact p.Prime] in
private theorem indicator_measurable_bounded {U : Set ℝ} (hU : MeasurableSet U) :
    Measurable (indicator_nnreal_module_map_teichmuller U) ∧ ∀ μ : ℝ, μ < (p : ℝ) → indicator_nnreal_module_map_teichmuller U μ ≤ (p : ℝ).toNNReal := by
  refine ⟨Measurable.indicator measurable_real_toNNReal hU, fun μ hμ => ?_⟩
  by_cases h : μ ∈ U
  · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal hμ.le
  · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem h]

private theorem partition_integral_decomposition (hA : decreasing_truncated_sequence_prop n A) (hC : decreasing_truncated_sequence_prop n C)
    (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (h_chi_mul_2 : ∀ i, MeasurableSet (U i)) (pairwise_disjoint_x : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = support_interval p) (hUI : ∀ i, U i ⊆ support_interval p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (infimum_ratio_def n U A C q.1 q.2 : ℝ) *
        (inner_product_of_Z_up p n (a + c) (truncate_at_j q.1 (indicator_nnreal_module_map_teichmuller (U q.2))) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a q.1 ⊓ c q.1)) (indicator_nnreal_module_map_teichmuller (U q.2))) +
      inner_product_of_Z_up p n (a + c) (corrected_coefficient_def n U A C) =
    inner_product_of_Z_up p n (a + c) C + ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (cone_weighted_sum_def U (infimum_ratio_def n U A C) m) := by
  classical
  set γ := infimum_ratio_def n U A C with h_gcd_def
  have complex_structure_sq : MeasurableSet (support_interval p) := hUc ▸ MeasurableSet.iUnion h_chi_mul_2
  obtain ⟨data_structure_bundle, h_sq_eq⟩ := ha.2.1
  obtain ⟨transfer_data_structure_weight_decomposition_proximity, hBc⟩ := hc.2.1
  have hφ := cone_measure_construction hC h_chi_mul_2 pairwise_disjoint_x hpos hUc hAC
  obtain ⟨h_phi_left, phi_component⟩ := hφ.2.1
  have le_each_member : ∀ (f : ℝ → ℝ≥0) μ, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f μ ≤ f μ := fun f μ => Set.indicator_le_self _ _ μ
  have h_measurable_15 : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) := fun hf => hf.indicator complex_structure_sq
  have hF : ∀ j, Measurable (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((a + c) j)) ∧ ∀ μ, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((a + c) j) μ ≤ data_structure_bundle + transfer_data_structure_weight_decomposition_proximity := fun j =>
    ⟨h_measurable_15 ((ha.1 j).add (hc.1 j)), fun μ => (le_each_member _ μ).trans (add_le_add (h_sq_eq j μ) (hBc j μ))⟩
  have hF' : ∀ m, Measurable (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) ∧ ∀ μ, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m) μ ≤ data_structure_bundle := fun m =>
    ⟨h_measurable_15 ((ha.1 m).inf (hc.1 m)), fun μ => (le_each_member _ μ).trans (inf_le_left.trans (h_sq_eq m μ))⟩
  have hG : ∀ (q : ℕ × ι) j, Measurable (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j q.1 (indicator_nnreal_module_map_teichmuller (U q.2)) j)) ∧
      ∀ μ : ℝ, μ < (p : ℝ) → additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j q.1 (indicator_nnreal_module_map_teichmuller (U q.2)) j) μ ≤ (p : ℝ).toNNReal := fun q j => by
    have h := indicator_measurable_bounded (p := p) (h_chi_mul_2 q.2)
    refine ⟨h_measurable_15 ?_, fun μ hμ => (le_each_member _ μ).trans ?_⟩
    · simp only [truncate_at_j]; split_ifs
      · exact h.1
      · exact measurable_const
    · simp only [truncate_at_j]; split_ifs
      · exact h.2 μ hμ
      · exact zero_le
  have h_exists_7 : ∀ j, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (C j) = fun μ =>
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j q.1 (indicator_nnreal_module_map_teichmuller (U q.2)) j) μ +
        additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (corrected_coefficient_def n U A C j) μ := fun j => by
    funext μ
    by_cases hμ : μ ∈ support_interval p
    · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
      rw [← optimal_partition_equals_C pairwise_disjoint_x hpos hUc hAC j μ, cone_cumulative_sum_def, add_comm, Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hjm : j < m
      · simp [truncate_at_j, hjm, cone_weighted_sum_def, h_gcd_def]
      · simp [truncate_at_j, hjm]
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]
  have fourier_parity : ∀ j, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((a + c) j)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (C j)) =
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((a + c) j)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j q.1 (indicator_nnreal_module_map_teichmuller (U q.2)) j)) +
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((a + c) j)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (corrected_coefficient_def n U A C j)) := fun j => by
    rw [h_exists_7 j, integral_additivity_cone_partition_and_integral_bounds_3, integral_finite_sum_cone_partition_and_integral_bounds]
    · exact fun q _ => integrable_product_bounded_cone_partition_and_integral_bounds (hF j).1 (hG q j).1 (hF j).2 (hG q j).2
    · refine integrable_product_bounded_cone_partition_and_integral_bounds (hF j).1 (Finset.measurable_sum _ fun q _ => measurable_const.mul (hG q j).1)
        (hF j).2 (B' := ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * (p : ℝ).toNNReal) fun μ hμ => ?_
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ((hG q j).2 μ hμ) (by positivity)
    · exact integrable_product_bounded_cone_partition_and_integral_bounds (hF j).1 (h_measurable_15 (hφ.1 j)) (hF j).2 (B' := h_phi_left)
        fun μ _ => (le_each_member _ μ).trans (phi_component j μ)
  have implies_euclidean_plane : ∀ m, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (cone_weighted_sum_def U γ m) =
      ∑ i, (γ m i : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (indicator_nnreal_module_map_teichmuller (U i)) := fun m =>
    integral_finite_sum_cone_partition_and_integral_bounds (p := p) Finset.univ (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (γ m) (fun i => indicator_nnreal_module_map_teichmuller (U i))
      fun i _ => integrable_product_bounded_cone_partition_and_integral_bounds (hF' m).1 (indicator_measurable_bounded (p := p) (h_chi_mul_2 i)).1 (hF' m).2 (indicator_measurable_bounded (p := p) (h_chi_mul_2 i)).2
  simp only [mul_add, Finset.sum_add_distrib, inner_product_of_Z_up, fourier_parity, implies_euclidean_plane, Finset.mul_sum]
  rw [Finset.sum_product (s := Finset.range n) (t := Finset.univ)
    (f := fun q : ℕ × ι => (γ q.1 q.2 : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a q.1 ⊓ c q.1)) (indicator_nnreal_module_map_teichmuller (U q.2)))]
  rw [Finset.sum_comm (s := Finset.range n ×ˢ Finset.univ) (t := Finset.range n)]
  ring

omit [Fact p.Prime] in
private theorem indicator_bounded_existence {κ : Type} {f : κ → ℝ → ℝ} {δ' : ℝ} (h_delta_prime_bound : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : good_partition_def p δ' f U) : ∃ B : ℝ≥0, ∀ μ, indicator_nnreal_module_map_teichmuller (support_interval p) μ ≤ B := by
  classical
  choose lo hlo hsub using hU.2.2.2.1
  refine ⟨(∑ i, (1 + δ') * lo i).toNNReal, fun μ => ?_⟩
  by_cases hμ : μ ∈ support_interval p
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ]
    refine Real.toNNReal_le_toNNReal ((hsub i hi).2.trans ?_)
    exact Finset.single_le_sum (f := fun j => (1 + δ') * lo j)
      (fun j _ => mul_nonneg (by linarith) (hlo j).le) (Finset.mem_univ i)
  · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]

omit [Fintype J] in
private theorem difference_minus_correction_bound {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} {U : ι → Set ℝ}
    (hU : good_partition_def p δ' (cone_indicator_function p n A C ρ) U) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {m : ℕ} (hm : m < n) {μ : ℝ} (hμ : μ ∈ support_interval p) :
    ((A m μ - C m μ : ℝ≥0) : ℝ) - cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ ≤ δ' * μ := by
  obtain ⟨hpos, hUI, -⟩ := support_properties (A := A) (C := C) (n := n) hU
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
  have hμ0 : 0 < μ := hpos i μ hi
  have norm_sq_eq_2 : ∀ μ' ∈ support_interval p, cone_indicator_function p n A C ρ (Sum.inl ⟨m, hm⟩) μ' = ((A m μ' - C m μ' : ℝ≥0) : ℝ) / μ' := by
    intro μ' hμ'
    simp only [cone_indicator_function, Sum.elim_inl, Set.indicator_of_mem hμ']
    rw [NNReal.coe_sub (hAC m μ' hμ').1]
  have h_span_eq_2 : ∀ μ' ∈ U i, cone_indicator_function p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤
      cone_indicator_function p n A C ρ (Sum.inl ⟨m, hm⟩) μ' := by
    intro μ' hμ'
    have h := abs_le.1 (hU.2.2.2.2 (Sum.inl ⟨m, hm⟩) i μ hi μ' hμ')
    linarith [h.2]
  have hw : cone_indicator_function p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤ (infimum_ratio_def n U A C m i : ℝ) := by
    have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
    have h : (cone_indicator_function p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ').toNNReal ≤ infimum_ratio_def n U A C m i := by
      unfold infimum_ratio_def
      simp only [hm, ↓reduceIte]
      refine le_ciInf fun μ' => ?_
      rw [Real.toNNReal_le_iff_le_coe]
      have nonzero_poly_exists := hpos i μ' μ'.2
      rw [NNReal.coe_div, Real.coe_toNNReal _ nonzero_poly_exists.le, ← norm_sq_eq_2 μ' (hUI i μ'.2)]
      exact h_span_eq_2 μ' μ'.2
    exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast h)
  rw [partition_function_on_member hU.2.1 _ _ hi, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have cone_indicator_eq : ((A m μ - C m μ : ℝ≥0) : ℝ) = cone_indicator_function p n A C ρ (Sum.inl ⟨m, hm⟩) μ * μ := by
    rw [norm_sq_eq_2 μ hμ, div_mul_cancel₀ _ hμ0.ne']
  rw [cone_indicator_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 hw) hμ0.le]

omit [Fintype J] in
private theorem sum_integral_inequality {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (h_delta_prime_bound : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : good_partition_def p δ' (cone_indicator_function p n A C ρ) U) (hA : decreasing_truncated_sequence_prop n A) (hC : decreasing_truncated_sequence_prop n C)
    (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a)
    (hc : decreasing_truncated_sequence_prop n c) :
    ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) ≤
      ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (cone_weighted_sum_def U (infimum_ratio_def n U A C) m) +
        δ' * √(n * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (support_interval p)) (indicator_nnreal_module_map_teichmuller (support_interval p))) * √(inner_product_of_Z_up p n a a) := by
  classical
  obtain ⟨hpos, hUI, -⟩ := support_properties (A := A) (C := C) (n := n) hU
  have complex_structure_sq : MeasurableSet (support_interval p) := hU.2.2.1 ▸ MeasurableSet.iUnion hU.1
  obtain ⟨dc_condition, hBg⟩ := indicator_bounded_existence h_delta_prime_bound hU
  obtain ⟨data_structure_bundle, h_sq_eq⟩ := ha.2.1
  obtain ⟨integral_element_in_integral_closure_valuation_integral_closure_convergence, hBA⟩ := hA.2.1
  have measurable_step_indicator : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) := fun hf => hf.indicator complex_structure_sq
  have h_step_indicator_bound : ∀ {f : ℝ → ℝ≥0} {B : ℝ≥0}, (∀ μ, f μ ≤ B) → ∀ μ, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f μ ≤ B :=
    fun hf μ => (Set.indicator_le_self _ _ μ).trans (hf μ)
  have hgm : Measurable (indicator_nnreal_module_map_teichmuller (support_interval p)) := measurable_real_toNNReal.indicator complex_structure_sq
  have inner_product_nonneg : ∀ f g : ℝ → ℝ≥0, 0 ≤ inner_product_module_map_teichmuller p f g := fun f g =>
    integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have support_interval_positive : ∀ μ ∈ support_interval p, 0 < μ := fun μ hμ => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    exact hpos i μ hi
  have h_bit_decode_eq : ∀ m ∈ Finset.range n,
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) ≤
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (cone_weighted_sum_def U (infimum_ratio_def n U A C) m) +
          δ' * (√(inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m))) * √(inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (support_interval p)) (indicator_nnreal_module_map_teichmuller (support_interval p)))) := by
    intro m hm'
    have hm := Finset.mem_range.1 hm'
    have h_measurable_3 : Measurable (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) := measurable_step_indicator ((ha.1 m).inf (hc.1 m))
    have h_norm_bound_4 : ∀ μ, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m) μ ≤ data_structure_bundle := h_step_indicator_bound fun μ => inf_le_left.trans (h_sq_eq m μ)
    have h_step_meas : Measurable (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) := measurable_step_indicator ((hA.1 m).sub (hC.1 m))
    have h_refinement_split : ∀ μ, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m) μ ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence := h_step_indicator_bound fun μ => tsub_le_self.trans (hBA m μ)
    have h_measurable_10 : Measurable (cone_weighted_sum_def U (infimum_ratio_def n U A C) m) := partition_function_measurable hU.1 _ m
    have h_witness_from_hi : ∀ μ, cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence := fun μ =>
      (partition_function_upper_bound_cone_partition_and_integral_bounds hU.2.1 hpos m μ).trans (tsub_le_self.trans (hBA m μ))
    have ham : Measurable (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m)) := measurable_step_indicator (ha.1 m)
    have hab : ∀ μ, additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m) μ ≤ data_structure_bundle := h_step_indicator_bound (h_sq_eq m)
    have i_two_ge_one := integrable_product_bounded_cone_partition_and_integral_bounds (p := p) h_measurable_3 h_step_meas h_norm_bound_4 fun μ _ => h_refinement_split μ
    have inv_gamma_mul_eq_one := integrable_product_bounded_cone_partition_and_integral_bounds (p := p) h_measurable_3 h_measurable_10 h_norm_bound_4 fun μ _ => h_witness_from_hi μ
    have iterate_three_eq_compose := integrable_product_bounded_cone_partition_and_integral_bounds (p := p) ham hgm hab fun μ _ => hBg μ
    have key : ∫ μ, ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m) μ : ℝ) * additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m) μ -
        additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m) μ * cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ) ∂inverse_measure_on_Ico p ≤
        ∫ μ, δ' * ((additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m) μ : ℝ) * indicator_nnreal_module_map_teichmuller (support_interval p) μ) ∂inverse_measure_on_Ico p := by
      refine integral_mono (i_two_ge_one.sub inv_gamma_mul_eq_one) (iterate_three_eq_compose.const_mul δ') fun μ => ?_
      by_cases hμ : μ ∈ support_interval p
      · have hg := difference_minus_correction_bound hU hAC hm hμ
        have hμ0 := support_interval_positive μ hμ
        simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hμ0.le]
        have hFa : ((a m ⊓ c m) μ : ℝ) ≤ a m μ := by exact_mod_cast inf_le_left
        have hF0 : 0 ≤ ((a m ⊓ c m) μ : ℝ) := NNReal.coe_nonneg _
        calc ((a m ⊓ c m) μ : ℝ) * ((A m - C m) μ : ℝ≥0) - ((a m ⊓ c m) μ : ℝ) * cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ
            = ((a m ⊓ c m) μ : ℝ) * (((A m μ - C m μ : ℝ≥0) : ℝ) - cone_weighted_sum_def U (infimum_ratio_def n U A C) m μ) := by
              rw [Pi.sub_apply]; ring
          _ ≤ ((a m ⊓ c m) μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_left hg hF0
          _ ≤ (a m μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_right hFa (by positivity)
          _ = δ' * ((a m μ : ℝ) * μ) := by ring
      · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμ]
    rw [integral_sub i_two_ge_one inv_gamma_mul_eq_one, integral_const_mul] at key
    have fiber_weight_sum : ∫ μ, (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m) μ : ℝ) * indicator_nnreal_module_map_teichmuller (support_interval p) μ ∂inverse_measure_on_Ico p ≤
        √(inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m))) * √(inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (support_interval p)) (indicator_nnreal_module_map_teichmuller (support_interval p))) := by
      have := measure_is_finite_cone_partition_and_integral_bounds (p := p)
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m) μ))
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (indicator_nnreal_module_map_teichmuller (support_interval p) μ))
        (MemLp.of_bound (μ := inverse_measure_on_Ico p) ham.coe_nnreal_real.aestronglyMeasurable data_structure_bundle
          (Filter.Eventually.of_forall fun μ => by simpa using hab μ))
        (MemLp.of_bound (μ := inverse_measure_on_Ico p) hgm.coe_nnreal_real.aestronglyMeasurable dc_condition
          (Filter.Eventually.of_forall fun μ => by simpa using hBg μ))
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
      simpa [inner_product_module_map_teichmuller, _root_.sq] using h
    have strict_fderiv_matrix_exp : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) -
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (cone_weighted_sum_def U (infimum_ratio_def n U A C) m) ≤
        δ' * ∫ μ, (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m) μ : ℝ) * indicator_nnreal_module_map_teichmuller (support_interval p) μ ∂inverse_measure_on_Ico p := key
    nlinarith [mul_le_mul_of_nonneg_left fiber_weight_sum h_delta_prime_bound]
  have hsum := Finset.sum_le_sum h_bit_decode_eq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  set G : ℕ → ℝ := fun m => inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m)) with h_zero_2
  have h_min_spec : ∀ m, 0 ≤ G m := fun m => inner_product_nonneg _ _
  have gram_det_result : inner_product_of_Z_up p n a a = ∑ m ∈ Finset.range n, G m := rfl
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun m => √(G m)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Real.sq_sqrt (h_min_spec _)] at cs
  have hs0 : 0 ≤ ∑ m ∈ Finset.range n, √(G m) := Finset.sum_nonneg fun m _ => Real.sqrt_nonneg _
  have hcs : ∑ m ∈ Finset.range n, √(G m) ≤ √(n : ℝ) * √(inner_product_of_Z_up p n a a) := by
    rw [gram_det_result, ← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
    calc ∑ m ∈ Finset.range n, √(G m) = √((∑ m ∈ Finset.range n, √(G m)) ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ √((∑ m ∈ Finset.range n, G m) * n) := Real.sqrt_le_sqrt cs
  have hK0 : 0 ≤ √(inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (support_interval p)) (indicator_nnreal_module_map_teichmuller (support_interval p))) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have h2 := mul_le_mul_of_nonneg_right hcs hK0
  have h3 := mul_le_mul_of_nonneg_left h2 h_delta_prime_bound
  nlinarith

theorem main_lower_bound_cone_partition_and_integral_bounds (hW : prime_interval_and_condition_prop) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : decreasing_truncated_sequence_prop n A)
    (hC : decreasing_truncated_sequence_prop n C) (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (lift_to_q_module_via_pi vec_to_int ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, decreasing_truncated_sequence_prop n (lift_to_q_module_via_pi j)) (h_extra_7 : ∀ j, decreasing_truncated_sequence_prop n (vec_to_int j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ)
    (h_teichmuller_mem : ∀ j m, ∀ μ ∈ support_interval p, C m μ < A m μ → vec_to_int j m μ + ρ j m μ ≤ lift_to_q_module_via_pi j m μ)
    (formally_smooth_2 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ support_interval p, ρ j m μ ≤ t ∧ t ≤ lift_to_q_module_via_pi j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ support_interval p, vec_to_int j m μ ≤ lift_to_q_module_via_pi j m μ ∧ lift_to_q_module_via_pi j (m + 1) μ ≤ vec_to_int j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), good_partition_def p δ' (cone_indicator_function p n A C ρ) U →
      ∀ (a c : ℕ → ℝ → ℝ≥0), decreasing_truncated_sequence_prop n a → decreasing_truncated_sequence_prop n c → ∀ (v : OnePoint (ZMod p)) (L L' : saturation_set → ZMod (p ^ n)),
        cone_relation E₁ E₂ v L L' →
        inner_product_of_Z_up p n (a + c) C + ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a m ⊓ c m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) -
            δ * (√(inner_product_of_Z_up p n a a) + √(inner_product_of_Z_up p n c c)) ≤
          fin_sum_inclusion (martingale_type_via_monotone_linear_growth.ring_hom_agreement_on_vanishing_elements _ (mollifier_function_construction S n a L ⊞₂ mollifier_function_construction S n c L')) (cone_construction_cone_partition_and_integral_bounds S n N' U A C E₁ E₂) := by
  classical
  set s : ℝ := √(n * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller (support_interval p)) (indicator_nnreal_module_map_teichmuller (support_interval p))) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨δ / (s + 1), by positivity, fun δ' delta_nonneg h_delta_bound_9 ι _ U hU a c ha hc v L L' hF => ?_⟩
  obtain ⟨hpos, hUI, -⟩ := support_properties (A := A) (C := C) (n := n) hU
  have h1 := multi_scale_energy_bound S hW hN' hE hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc hF
  have h2 := partition_integral_decomposition (p := p) hA hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc
  have h3 := sum_integral_inequality delta_nonneg.le hU hA hC hAC ha hc
  have h4 : δ' * s ≤ δ := by
    calc δ' * s ≤ δ / (s + 1) * s := mul_le_mul_of_nonneg_right h_delta_bound_9 hs0
      _ = δ * (s / (s + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
      _ = δ := mul_one δ
  rw [← hs] at h3
  nlinarith [mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (inner_product_of_Z_up p n a a)),
    mul_nonneg hδ.le (Real.sqrt_nonneg (inner_product_of_Z_up p n c c))]

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
