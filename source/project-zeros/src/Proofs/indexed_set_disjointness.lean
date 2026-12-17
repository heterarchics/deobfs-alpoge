module
public import Proofs.diophantine_approximation_stability

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.indexed_set_covering_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem disjoint_sets_strict_order (g : Parameters) {i j : ℕ} (hij : i < j) : Disjoint (g.pairing_map i) (g.pairing_map j) := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hc : ((i : ℝ) + 1) ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have e : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((j : ℝ) * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc g.h_eta_pos_4.le)
  have := mul_le_mul_of_nonneg_left e g.beta_pos_x.le
  linarith

private theorem disjoint_sets_neq (g : Parameters) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.pairing_map i) (g.pairing_map j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact disjoint_sets_strict_order g h
  · exact (disjoint_sets_strict_order g h).symm

private theorem fiber_block_membership_equiv (E : main_structure_spectral_character_approximation L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.pairing_map i) :
    μ ∈ E.union_of_sets_for_block j ↔ i ∈ E.index_block j := by
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion₂]
  constructor
  · rintro ⟨t, ht, hμt⟩
    by_cases hti : t = i
    · exact hti ▸ ht
    · exact absurd hμ (Set.disjoint_left.mp (disjoint_sets_neq E.g hti) hμt)
  · intro hi
    exact ⟨i, hi, hμ⟩

private theorem index_uniqueness_from_element (E : main_structure_spectral_character_approximation L) {t j j' : ℕ} (h : t ∈ E.index_block j) (h' : t ∈ E.index_block j') :
    j = j' := by
  simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at h h'
  have hN : 0 < E.N₁ := lt_of_lt_of_le two_pos E.h_n1_lower_bound
  have a1 : j < j' + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  have a2 : j' < j + 1 := Nat.lt_of_mul_lt_mul_right (a := E.N₁) (by omega)
  omega

private theorem intervals_disjoint (E : main_structure_spectral_character_approximation L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.union_of_sets_for_block j)
    (h' : μ ∈ E.union_of_sets_for_block j') : j = j' := by
  have h0 := h
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion₂] at h0
  obtain ⟨t, ht, hμt⟩ := h0
  exact index_uniqueness_from_element E ht ((fiber_block_membership_equiv E hμt).mp h')

private theorem set_measurable_partition_fiber_structure (E : main_structure_spectral_character_approximation L) (j : ℕ) : MeasurableSet (E.union_of_sets_for_block j) := by
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block]
  exact Finset.measurableSet_biUnion _ fun t _ => by
    simp only [Parameters.pairing_map]
    exact measurableSet_Ioc

theorem construction_preserves_property_indexed_set_covering_construction (E : main_structure_spectral_character_approximation L) {m r : ℕ} {f : main_structure_spectral_character_approximation.quotient_valid_sections L} (h : E.filtration_data_field_galois_approximation m r f) : bounded_measurable_function.is_pull_family E.g m (E.mk_word f) := by
  obtain ⟨F, ⟨-, -, hle⟩, h_extra_hypothesis_4⟩ := h
  have hfm : ∀ τ j, f τ j ≤ m := fun τ j => h_extra_hypothesis_4 ▸ hle r le_rfl τ j
  intro τ
  have padic_val_bound : ∀ k μ, E.mk_word f τ k μ ≤ 1 := by
    intro k μ
    simp only [main_structure_spectral_character_approximation.mk_word]
    by_cases hex : ∃ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j
    · obtain ⟨j, hj, hμ⟩ := hex
      rw [Finset.sum_eq_single j]
      · split_ifs
        · simp [Set.indicator_of_mem hμ]
        · exact zero_le_one
      · intro j' _ kernel_nonzero_2
        have hμ' : μ ∉ E.union_of_sets_for_block j' := fun h' => kernel_nonzero_2 (intervals_disjoint E h' hμ)
        simp [Set.indicator_of_notMem hμ']
      · intro hj'
        exact absurd hj hj'
    · push_neg at hex
      refine (Finset.sum_eq_zero fun j hj => ?_).le.trans zero_le_one
      simp [Set.indicator_of_notMem (hex j hj)]
  refine ⟨⟨fun k => ?_, ⟨1, padic_val_bound⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨fun k i hi μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩,
    padic_val_bound⟩
  · show Measurable fun μ => ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
      (if k < f τ j then (E.union_of_sets_for_block j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const.indicator (set_measurable_partition_fiber_structure E j)
    · exact measurable_const
  · simp only [main_structure_spectral_character_approximation.mk_word]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · positivity
    · exact le_rfl
  · funext μ
    simp only [main_structure_spectral_character_approximation.mk_word, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ¬ k < f τ j := by have := hfm τ j; omega
    simp [this]
  · simp only [main_structure_spectral_character_approximation.mk_word]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : μ ∈ E.union_of_sets_for_block j ↔ μ' ∈ E.union_of_sets_for_block j :=
      (fiber_block_membership_equiv E hμ).trans (fiber_block_membership_equiv E hμ').symm
    by_cases hj : μ ∈ E.union_of_sets_for_block j
    · simp [Set.indicator_of_mem hj, Set.indicator_of_mem (e.mp hj)]
    · simp [Set.indicator_of_notMem hj, Set.indicator_of_notMem (fun h' => hj (e.mpr h'))]
  · simp only [main_structure_spectral_character_approximation.mk_word]
    refine Finset.sum_eq_zero fun j hj => ?_
    have log_height_bound_2 : μ ∉ E.union_of_sets_for_block j := by
      intro opaque_X_property_from_group_data
      simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion₂] at opaque_X_property_from_group_data
      obtain ⟨t, ht, hμt⟩ := opaque_X_property_from_group_data
      have j_not_in_k : j < E.alg_closure_zmod_p_unitary_approximation_setup := Finset.mem_range.mp hj
      have weighted_sum_bound_sieve_approximation_implications : t < E.g.K := by
        simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at ht
        have h3 : (j + 1) * E.N₁ ≤ E.alg_closure_zmod_p_unitary_approximation_setup * E.N₁ := Nat.mul_le_mul_right _ j_not_in_k
        have h4 := E.frame_K_transformation
        rw [h4, Nat.mul_comm E.N₁]
        omega
      exact hμ t weighted_sum_bound_sieve_approximation_implications hμt
    simp [Set.indicator_of_notMem log_height_bound_2]

end spectral_character_approximation.indexed_set_covering_construction

end
