module
public import Proofs.iterated_sequence_build
public import Proofs.weighted_sum_truncation
public import Proofs.exponential_threshold_sequence_2
public import Proofs.eigenvalue_count_regulator_bounds
public import Proofs.projection_contraction_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.vertex_modification_approximation_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace column_truncation_submodule

theorem g_fiber_injective (g : Parameters) {i t : ℕ} {μ : ℝ} (hi : μ ∈ g.pairing_map i) (ht : μ ∈ g.pairing_map t) : i = t := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.pairing_map a → μ ∈ g.pairing_map b → False := by
    intro a b hab ha hb
    have h_embedding_prop_2 : a + 1 ≤ b := hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h_embedding_prop_2
    have h1 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.h_eta_pos_4.le)) g.beta_pos_x.le
    simp only [Parameters.pairing_map, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i t with h | h | h
  · exact (key h hi ht).elim
  · exact h
  · exact (key h ht hi).elim

theorem block_membership_unique (E : main_structure_spectral_character_approximation L) {j j' t : ℕ} (h : t ∈ E.index_block j) (h' : t ∈ E.index_block j') : j = j' := by
  simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at h h'
  have key : ∀ {a b : ℕ}, a < b → t < (a + 1) * E.N₁ - 1 → b * E.N₁ ≤ t → False := by
    intro a b hab ha hb
    have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab)
    exact lt_irrefl t (lt_of_lt_of_le (lt_of_lt_of_le ha (Nat.sub_le _ _)) (h1.trans hb))
  rcases lt_trichotomy j j' with hl | hl | hl
  · exact (key hl h.2 h'.1).elim
  · exact hl
  · exact (key hl h'.2 h.1).elim

theorem set_index_unique (E : main_structure_spectral_character_approximation L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.union_of_sets_for_block j) (h' : μ ∈ E.union_of_sets_for_block j') :
    j = j' := by
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', h_mu_neg⟩ := h'
  rw [g_fiber_injective E.g hμt h_mu_neg] at ht
  exact block_membership_unique E ht ht'

theorem fiber_block_membership_equiv (E : main_structure_spectral_character_approximation L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.pairing_map i) :
    μ ∈ E.union_of_sets_for_block j ↔ i ∈ E.index_block j := by
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [g_fiber_injective E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem partition_index_bounded_by_K (E : main_structure_spectral_character_approximation L) {j t : ℕ} (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) (ht : t ∈ E.index_block j) : t < E.g.K := by
  simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at ht
  rw [E.frame_K_transformation]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem set_measurable_partition_fiber_structure (E : main_structure_spectral_character_approximation L) (j : ℕ) : MeasurableSet (E.union_of_sets_for_block j) := by
  unfold main_structure_spectral_character_approximation.union_of_sets_for_block
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

theorem step_function_bounded_by_one_partition_fiber_structure (E : main_structure_spectral_character_approximation L) {v : weight_function_type L} (boolean_component_weight : ∀ τ j k, v τ j k ≤ 1) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.weighted_step_function v τ k μ ≤ 1 := by
  classical
  simp only [main_structure_spectral_character_approximation.weighted_step_function]
  by_cases hμ : ∃ j₀ ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j₀
  · obtain ⟨j₀, sieve_bound, h_witness⟩ := hμ
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem h_witness, Pi.one_apply, mul_one]
      exact boolean_component_weight τ j₀ k
    · intro b _ hb
      have hb' : μ ∉ E.union_of_sets_for_block b := fun h => hb (set_index_unique E h h_witness)
      simp [Set.indicator_apply, hb']
    · intro h
      exact (h sieve_bound).elim
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro j hj
      have hj' : μ ∉ E.union_of_sets_for_block j := fun h => hμ ⟨j, hj, h⟩
      simp [Set.indicator_apply, hj']

theorem step_function_measurable_partition_fiber_structure (E : main_structure_spectral_character_approximation L) (v : weight_function_type L) (τ : L ≃ₐ[ℚ] L) : E.g.consistent_weighting (E.weighted_step_function v τ) := by
  classical
  refine ⟨fun k i _ μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩
  · simp only [main_structure_spectral_character_approximation.weighted_step_function]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    by_cases hc : i ∈ E.index_block j
    · rw [Set.indicator_of_mem ((fiber_block_membership_equiv E hμ).2 hc),
        Set.indicator_of_mem ((fiber_block_membership_equiv E hμ').2 hc)]
      rfl
    · have h1 : μ ∉ E.union_of_sets_for_block j := fun h => hc ((fiber_block_membership_equiv E hμ).1 h)
      have h2 : μ' ∉ E.union_of_sets_for_block j := fun h => hc ((fiber_block_membership_equiv E hμ').1 h)
      simp [Set.indicator_apply, h1, h2]
  · simp only [main_structure_spectral_character_approximation.weighted_step_function]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h1 : μ ∉ E.union_of_sets_for_block j := by
      intro h
      simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop] at h
      obtain ⟨t, ht, hμt⟩ := h
      exact hμ t (partition_index_bounded_by_K E (Finset.mem_range.mp hj) ht) hμt
    simp [Set.indicator_apply, h1]

theorem step_function_family_is_simple (E : main_structure_spectral_character_approximation L) {v : weight_function_type L} {m : ℕ} (boolean_component_weight : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function v) := by
  intro τ
  refine ⟨⟨fun k => ?_, ⟨1, fun k μ => step_function_bounded_by_one_partition_fiber_structure E boolean_component_weight τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩,
    step_function_measurable_partition_fiber_structure E v τ, fun k μ => step_function_bounded_by_one_partition_fiber_structure E boolean_component_weight τ k μ⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, v τ j k * (E.union_of_sets_for_block j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (set_measurable_partition_fiber_structure E j)).const_mul _)
  · simp only [main_structure_spectral_character_approximation.weighted_step_function]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [main_structure_spectral_character_approximation.weighted_step_function, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem bounded_v_le_f_upper_bound (E : main_structure_spectral_character_approximation L) {v : weight_function_type L} {g : quotient_valid_sections L} (boolean_component_weight : ∀ τ j k, v τ j k ≤ 1)
    (h0 : ∀ τ j k, ¬ k < g τ j → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.weighted_step_function v τ k μ ≤ E.mk_word g τ k μ := by
  classical
  simp only [main_structure_spectral_character_approximation.weighted_step_function, main_structure_spectral_character_approximation.mk_word]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < g τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (boolean_component_weight τ j k)
  · rw [if_neg hk, h0 τ j k hk, zero_mul]

theorem involution_idempotent (E : main_structure_spectral_character_approximation L) (x : (L ≃ₐ[ℚ] L) × ℕ) : E.galois_action_shift (E.galois_action_shift x) = E.galois_action_shift x := by
  have hm := E.m_one_ge_one
  have h1 := Nat.div_add_mod' (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) (show E.m₁ > 0 by omega)
  have h3 := Nat.div_mul_le_self (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) E.m₁
  have h0 : (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (x.2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0 := by
    apply Nat.div_eq_of_lt
    omega
  show (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (x.2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁) *
      (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁) * x.1),
    x.2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ * E.m₁ + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (x.2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
      (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁) * x.1, x.2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ * E.m₁)
  rw [h0, pow_zero, one_mul, zero_mul, add_zero]

theorem height_pair_preserves_degree_bound (E : main_structure_spectral_character_approximation L) {x : (L ≃ₐ[ℚ] L) × ℕ} (hx : x.2 < E.alg_closure_zmod_p_unitary_approximation_setup) : (E.galois_action_shift x).2 < E.alg_closure_zmod_p_unitary_approximation_setup := by
  have h3 := Nat.div_mul_le_self (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) E.m₁
  show x.2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup
  omega

end column_truncation_submodule

end spectral_character_approximation.main_structure_spectral_character_approximation.vertex_modification_approximation_bound
