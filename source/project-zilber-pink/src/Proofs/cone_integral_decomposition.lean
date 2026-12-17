module
public import Proofs.cone_measure_pairing

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.cone_constant_subtraction_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space
open additive_combinatorics_sieve.Cone.cone_convolution_energy

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def cone_subtract_constant (n : ℕ) (r : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => a i μ - truncate_at_j n (fun _ : ℝ => r) i μ

theorem constant_sequence_has_property (n : ℕ) (r : ℝ≥0) : decreasing_truncated_sequence_prop n (truncate_at_j n (fun _ : ℝ => r)) := by
  refine ⟨fun i => ?_, ⟨r, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold truncate_at_j; split_ifs
    · exact measurable_const
    · exact measurable_const
  · unfold truncate_at_j; split_ifs
    · exact le_rfl
    · exact zero_le
  · unfold truncate_at_j; split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le | omega
  · unfold truncate_at_j; rw [if_neg (by omega)]

theorem constant_sequence_evaluates_to_r {r : ℝ≥0} {i : ℕ} (hi : i < n) (μ : ℝ) : truncate_at_j n (fun _ : ℝ => r) i μ = r := by
  simp only [truncate_at_j, if_pos hi]

theorem cone_subtract_preserves_property (ha : decreasing_truncated_sequence_prop n a) (r : ℝ≥0) : decreasing_truncated_sequence_prop n (cone_subtract_constant n r a) := by
  have hβ := constant_sequence_has_property n r
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun i => (ha.1 i).sub (hβ.1 i), ⟨B, fun i μ => tsub_le_self.trans (hB i μ)⟩, fun i μ => ?_,
    fun i hi => ?_⟩
  · unfold cone_subtract_constant
    by_cases h : i + 1 < n
    · rw [constant_sequence_evaluates_to_r h, constant_sequence_evaluates_to_r (by omega)]
      exact tsub_le_tsub_right (ha.2.2.1 i μ) r
    · rw [ha.2.2.2 (i + 1) (by omega), Pi.zero_apply, zero_tsub]
      exact zero_le
  · funext μ
    simp [cone_subtract_constant, ha.2.2.2 i hi]

theorem cone_decomposition_identity (ha : decreasing_truncated_sequence_prop n a) {r : ℝ≥0} (hra : ∀ μ ∈ support_interval p, r ≤ a (n - 1) μ) (i : ℕ) :
    ∀ μ ∈ support_interval p, a i μ = (truncate_at_j n (fun _ : ℝ => r) + cone_subtract_constant n r a) i μ := by
  intro μ hμ
  have hanti : Antitone fun k => a k μ := antitone_nat_of_succ_le fun k => ha.2.2.1 k μ
  show a i μ = truncate_at_j n (fun _ : ℝ => r) i μ + (a i μ - truncate_at_j n (fun _ : ℝ => r) i μ)
  rw [add_tsub_cancel_of_le]
  by_cases h : i < n
  · rw [constant_sequence_evaluates_to_r h]
    exact (hra μ hμ).trans (hanti (by omega : i ≤ n - 1))
  · simp only [truncate_at_j, if_neg h, Pi.zero_apply]
    exact zero_le

theorem indicator_is_in_cone (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) :
    measurable_bdd_above_on_Ico p (indicator_nnreal_module_map_teichmuller U) :=
  ⟨measurable_real_toNNReal.indicator hU, ⟨p, by rintro _ ⟨μ, -, rfl⟩; exact cone_measure_le_p hW hUI μ⟩⟩

theorem entropy_additivity_entropy_bilinear_form_identities (hW : prime_interval_and_condition_prop) {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ, g μ ≤ B') {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f + g)) γ = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f) γ + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) γ := by
  have h : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (f + g) = additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f + additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g := by
    funext μ
    by_cases hμ : μ ∈ support_interval p
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ]
    · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]
  rw [h, cone_dist_symm (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f + additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g) γ, p_functional_additive_in_second_arg (cone_of_bounded_function_is_valid hW hf hfB) (cone_of_bounded_function_is_valid hW hg hgB) hγ,
    cone_dist_symm γ (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p f), cone_dist_symm γ (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p g)]

theorem cone_integral_shift_identity (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) (ha : decreasing_truncated_sequence_prop n a)
    (hc : decreasing_truncated_sequence_prop n c) (m i : ℕ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((a + c) i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i)) +
                                         (if i = m then inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c i)) (indicator_nnreal_module_map_teichmuller U) else 0) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (a i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i)) +
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i)) := by
  have hγ := indicator_is_in_cone hW hU hUI
  have hcg : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (indicator_nnreal_module_map_teichmuller U) = indicator_nnreal_module_map_teichmuller U := by simpa using cone_scaling_idempotent hUI (1 : ℝ≥0)
  obtain ⟨data_structure_bundle, h_sq_eq⟩ := ha.2.1
  obtain ⟨transfer_data_structure_weight_decomposition_proximity, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · rw [show truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i = indicator_nnreal_module_map_teichmuller U by simp [truncate_at_j, h],
      show truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i = indicator_nnreal_module_map_teichmuller U by simp [truncate_at_j, show i < m + 1 by omega], hcg, if_neg h.ne,
      add_zero, Pi.add_apply]
    exact entropy_additivity_entropy_bilinear_form_identities hW (ha.1 i) (hc.1 i) (h_sq_eq i) (hBc i) hγ
  · subst h
    rw [show truncate_at_j i (indicator_nnreal_module_map_teichmuller U) i = 0 by simp [truncate_at_j], show truncate_at_j (i + 1) (indicator_nnreal_module_map_teichmuller U) i = indicator_nnreal_module_map_teichmuller U by simp [truncate_at_j],
      if_pos rfl, hcg, at_zero_is_zero_cone_convolution_energy]
    simp only [cone_dist_zero_right, zero_add]
  · rw [show truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i = 0 by simp [truncate_at_j, show ¬ i < m by omega],
      show truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i = 0 by simp [truncate_at_j, show ¬ i < m + 1 by omega], if_neg h.ne', at_zero_is_zero_cone_convolution_energy]
    simp only [cone_dist_zero_right, add_zero]

theorem cone_integral_sum_identity (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p)
    (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {m : ℕ} (hm : m < n) :
    inner_product_of_Z_up p n (a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c m)) (indicator_nnreal_module_map_teichmuller U) =
      inner_product_of_Z_up p n a (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_of_Z_up p n c (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U)) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => cone_integral_shift_identity hW hU hUI ha hc m i
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm)] at h
  unfold inner_product_of_Z_up
  exact h

theorem cone_integral_decomposition_with_bound (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p) (ha : decreasing_truncated_sequence_prop n a)
    (hc : decreasing_truncated_sequence_prop n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ support_interval p, r ≤ a (n - 1) μ)
    (h_basis_ext : ∀ μ ∈ U, c m μ + r ≤ a m μ) (i : ℕ) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((a + c) i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i)) +
                                         (if i = m then inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c i)) (indicator_nnreal_module_map_teichmuller U) else 0) =
      (if i < m then inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun _ : ℝ => r)) (indicator_nnreal_module_map_teichmuller U) else 0) +
        (inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((cone_subtract_constant n r a + c) i)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i)) +
          inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_subtract_constant n r a i ⊓ c i))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i - truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i))) := by
  have hγ := indicator_is_in_cone hW hU hUI
  have hcg : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (indicator_nnreal_module_map_teichmuller U) = indicator_nnreal_module_map_teichmuller U := by simpa using cone_scaling_idempotent hUI (1 : ℝ≥0)
  have ha' := cone_subtract_preserves_property ha r
  obtain ⟨data_structure_bundle, h_sq_eq⟩ := ha'.2.1
  obtain ⟨transfer_data_structure_weight_decomposition_proximity, hBc⟩ := hc.2.1
  rcases lt_trichotomy i m with h | h | h
  · have opaque_X_property_from_group_data : i < n := by omega
    rw [show truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i = indicator_nnreal_module_map_teichmuller U by simp [truncate_at_j, h],
      show truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i = indicator_nnreal_module_map_teichmuller U by simp [truncate_at_j, show i < m + 1 by omega], tsub_self, at_zero_is_zero_cone_convolution_energy,
      if_neg h.ne, if_pos h]
    simp only [cone_dist_zero_right,         hcg, add_zero]
    have hsum : additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((a + c) i) = additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p ((fun _ : ℝ => r) + (cone_subtract_constant n r a + c) i) := by
      funext μ
      by_cases hμ : μ ∈ support_interval p
      · simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, Pi.add_apply]
        rw [cone_decomposition_identity             ha hra i μ hμ]
        simp only [Pi.add_apply, constant_sequence_evaluates_to_r opaque_X_property_from_group_data, add_assoc]
      · simp [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ]
    rw [hsum]
    exact entropy_additivity_entropy_bilinear_form_identities hW measurable_const ((ha'.1 i).add (hc.1 i)) (fun _ => le_rfl) (B' := data_structure_bundle + transfer_data_structure_weight_decomposition_proximity)
      (fun μ => add_le_add (h_sq_eq i μ) (hBc i μ)) hγ
  · subst h
    rw [show truncate_at_j i (indicator_nnreal_module_map_teichmuller U) i = 0 by simp [truncate_at_j], show truncate_at_j (i + 1) (indicator_nnreal_module_map_teichmuller U) i = indicator_nnreal_module_map_teichmuller U by simp [truncate_at_j],
      tsub_zero, if_pos rfl, if_neg (lt_irrefl i), hcg, at_zero_is_zero_cone_convolution_energy]
    simp only [cone_dist_zero_right, zero_add]
    unfold inner_product_module_map_teichmuller
    congr 1
    funext μ
    by_cases hμU : μ ∈ U
    · have hμ := hUI hμU
      have hle : c i μ ≤ cone_subtract_constant n r a i μ := by
        unfold cone_subtract_constant
        rw [constant_sequence_evaluates_to_r hm]
        exact le_tsub_of_add_le_right (h_basis_ext μ hμU)
      simp only [additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, Pi.inf_apply]
      rw [inf_eq_right.2 hle]
    · simp [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hμU]
  · rw [show truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i = 0 by simp [truncate_at_j, show ¬ i < m by omega],
      show truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i = 0 by simp [truncate_at_j, show ¬ i < m + 1 by omega], if_neg h.ne',
      if_neg (by omega : ¬ i < m), tsub_self, at_zero_is_zero_cone_convolution_energy]
    simp only [cone_dist_zero_right, add_zero]

theorem cone_integral_full_decomposition (hW : prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ support_interval p)
    (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {m : ℕ} (hm : m < n) {r : ℝ≥0} (hra : ∀ μ ∈ support_interval p, r ≤ a (n - 1) μ)
    (h_basis_ext : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    inner_product_of_Z_up p n (a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (c m)) (indicator_nnreal_module_map_teichmuller U) =
      m * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun _ : ℝ => r)) (indicator_nnreal_module_map_teichmuller U) +
        (inner_product_of_Z_up p n (cone_subtract_constant n r a + c) (truncate_at_j m (indicator_nnreal_module_map_teichmuller U)) +
          ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (cone_subtract_constant n r a i ⊓ c i))
            (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (truncate_at_j (m + 1) (indicator_nnreal_module_map_teichmuller U) i - truncate_at_j m (indicator_nnreal_module_map_teichmuller U) i))) := by
  have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.range n) => cone_integral_decomposition_with_bound hW hU hUI ha hc hm hra h_basis_ext i
  have hs : ∑ i ∈ Finset.range n, (if i < m then inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun _ : ℝ => r)) (indicator_nnreal_module_map_teichmuller U) else 0) =
      m * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (fun _ : ℝ => r)) (indicator_nnreal_module_map_teichmuller U) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_ite_eq' (Finset.range n) m, if_pos (Finset.mem_range.2 hm), hs] at h
  unfold inner_product_of_Z_up
  exact h

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds.cone_constant_subtraction_decomposition
