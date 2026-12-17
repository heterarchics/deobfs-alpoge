module

public import Proofs.weighted_sum_truncation
public import Proofs.galois_field_decomposition
public import Proofs.weighted_indicator_integral

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace partition_weights_and_step_functions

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

theorem partition_index_bounded_by_K (E : main_structure_spectral_character_approximation L) {j t : ℕ} (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) (ht : t ∈ E.index_block j) : t < E.g.K := by
  simp only [main_structure_spectral_character_approximation.index_block, Finset.mem_Ico] at ht
  rw [E.frame_K_transformation]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.alg_closure_zmod_p_unitary_approximation_setup := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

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

theorem fiber_block_membership_equiv (E : main_structure_spectral_character_approximation L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.pairing_map i) :
    μ ∈ E.union_of_sets_for_block j ↔ i ∈ E.index_block j := by
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [g_fiber_injective E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem set_index_unique (E : main_structure_spectral_character_approximation L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.union_of_sets_for_block j) (h' : μ ∈ E.union_of_sets_for_block j') : j = j' := by
  simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', h_mu_neg⟩ := h'
  rw [g_fiber_injective E.g hμt h_mu_neg] at ht
  exact block_membership_unique E ht ht'

theorem set_measurable_partition_fiber_structure (E : main_structure_spectral_character_approximation L) (j : ℕ) : MeasurableSet (E.union_of_sets_for_block j) := by
  unfold main_structure_spectral_character_approximation.union_of_sets_for_block
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

open Classical in
theorem weight_def_unfold (E : main_structure_spectral_character_approximation L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.multi_pair_truncation σ r τ j k =
      if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0 := rfl

theorem fixed_pair_in_index_set (E : main_structure_spectral_character_approximation L) {τ : L ≃ₐ[ℚ] L} {j : ℕ} (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) (ht : E.galois_action_shift (τ, j) = (τ, j)) :
    (τ, j) ∈ E.product_of_G := by
  classical
  simp only [main_structure_spectral_character_approximation.product_of_G, Finset.mem_image]
  exact ⟨(τ, j), by simp [hj], ht⟩

theorem weight_bounded_by_one_partition_fiber_structure (E : main_structure_spectral_character_approximation L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.product_of_G, ∀ k, σ V k ≤ E.A) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) : E.multi_pair_truncation σ r τ j k ≤ 1 := by
  rw [weight_def_unfold]
  split_ifs with hc
  · have h1 : σ (τ, j) k / (E.A : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (hσ _ (fixed_pair_in_index_set E hc.1 hc.2.1) k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem weight_antitone_in_k (E : main_structure_spectral_character_approximation L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.product_of_G, Antitone (σ V)) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.multi_pair_truncation σ r τ j (k + 1) ≤ E.multi_pair_truncation σ r τ j k := by
  rw [weight_def_unfold, weight_def_unfold]
  by_cases hc : j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ k + 1 < r
  · have h_ker_finrank_eq : k < r := by have := hc.2.2; omega
    have hc' : j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ k < r := ⟨hc.1, hc.2.1, h_ker_finrank_eq⟩
    rw [if_pos hc, if_pos hc']
    exact Real.toNNReal_le_toNNReal
      (div_le_div_of_nonneg_right (hσ _ (fixed_pair_in_index_set E hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
  · rw [if_neg hc]
    exact zero_le

theorem weight_vanishes_beyond_r (E : main_structure_spectral_character_approximation L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {r k : ℕ} (hk : r ≤ k)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.multi_pair_truncation σ r τ j k = 0 := by
  rw [weight_def_unfold, if_neg]
  rintro ⟨_, _, h⟩
  omega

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

theorem step_function_is_simple (E : main_structure_spectral_character_approximation L) {v : weight_function_type L} {m : ℕ} (boolean_component_weight : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) :
    decreasing_truncated_sequence_prop m (E.weighted_step_function v τ) := by
  refine ⟨fun k => ?_, ⟨1, fun k μ => step_function_bounded_by_one_partition_fiber_structure E boolean_component_weight τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, v τ j k * (E.union_of_sets_for_block j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (set_measurable_partition_fiber_structure E j)).const_mul _)
  · simp only [main_structure_spectral_character_approximation.weighted_step_function]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [main_structure_spectral_character_approximation.weighted_step_function, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem step_function_family_is_simple (E : main_structure_spectral_character_approximation L) {v : weight_function_type L} {m : ℕ} (boolean_component_weight : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function v) :=
  fun τ => ⟨step_function_is_simple E boolean_component_weight hanti hm τ, step_function_measurable_partition_fiber_structure E v τ, fun k μ => step_function_bounded_by_one_partition_fiber_structure E boolean_component_weight τ k μ⟩

theorem energy_sum_identity (E : main_structure_spectral_character_approximation L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m)
    (h0 : ∀ V j, 0 ≤ σ V j) (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) ^ 2 * automorphism_family_distance m (E.weighted_step_function (E.multi_pair_truncation σ F)) (E.weighted_step_function (E.multi_pair_truncation σ F)) =
      ∑ V ∈ E.product_of_G, E.eta_times_n1_minus_one * ∑ j ∈ Finset.range F, σ V j ^ 2 := by
  classical
  have hind : ∀ j μ, (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.index_block j, (E.g.pairing_map t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.union_of_sets_for_block j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.index_block j, μ ∈ E.g.pairing_map t := by
        simpa [main_structure_spectral_character_approximation.union_of_sets_for_block] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (fun h => ht' (g_fiber_injective E.g h hμt)) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.index_block j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.h_n1_lower_bound
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [main_structure_spectral_character_approximation.index_block, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have h_eval_zero_4 : ∀ j, IntegrableOn (fun μ : ℝ => (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => weighted_indicator_integral.indicator_div_integrable_on_positive_reals E.g t
  have h_finite_set_3 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ / μ = E.eta_times_n1_minus_one := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => weighted_indicator_integral.indicator_div_integrable_on_positive_reals E.g t]
    simp_rw [weighted_indicator_integral.indicator_integral_equals_eta]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, main_structure_spectral_character_approximation.eta_times_n1_minus_one]
  have hsq : ∀ τ k μ, ((E.weighted_step_function (E.multi_pair_truncation σ F) τ k μ : ℝ≥0) : ℝ) * ((E.weighted_step_function (E.multi_pair_truncation σ F) τ k μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (E.multi_pair_truncation σ F τ j k : ℝ) ^ 2 * (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ := by
    intro τ k μ
    simp only [main_structure_spectral_character_approximation.weighted_step_function, NNReal.coe_sum]
    by_cases hμ : ∃ j₀ ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j₀
    · obtain ⟨j₀, sieve_bound, h_witness⟩ := hμ
      have hz : ∀ b ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, b ≠ j₀ → μ ∉ E.union_of_sets_for_block b :=
        fun b _ hb h => hb (set_index_unique E h h_witness)
      have e1 : ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, ((E.multi_pair_truncation σ F τ j k * (E.union_of_sets_for_block j).indicator 1 μ : ℝ≥0) : ℝ) =
          E.multi_pair_truncation σ F τ j₀ k := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, h_witness]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h sieve_bound).elim
      have e2 : ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (E.multi_pair_truncation σ F τ j k : ℝ) ^ 2 * (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ =
          (E.multi_pair_truncation σ F τ j₀ k : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, h_witness]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h sieve_bound).elim
      rw [e1, e2, sq]
    · have hz : ∀ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, μ ∉ E.union_of_sets_for_block j := fun j hj h => hμ ⟨j, hj, h⟩
      have e1 : ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, ((E.multi_pair_truncation σ F τ j k * (E.union_of_sets_for_block j).indicator 1 μ : ℝ≥0) : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      have e2 : ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (E.multi_pair_truncation σ F τ j k : ℝ) ^ 2 * (E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ =
          0 := Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      rw [e1, e2, mul_zero]
  have smear_eq_sum_elim : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ),
      ((E.weighted_step_function (E.multi_pair_truncation σ F) τ k μ : ℝ≥0) : ℝ) * ((E.weighted_step_function (E.multi_pair_truncation σ F) τ k μ : ℝ≥0) : ℝ) / μ =
        ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (E.multi_pair_truncation σ F τ j k : ℝ) ^ 2 * E.eta_times_n1_minus_one := by
    intro τ k
    have h : (fun μ : ℝ => ((E.weighted_step_function (E.multi_pair_truncation σ F) τ k μ : ℝ≥0) : ℝ) *
        ((E.weighted_step_function (E.multi_pair_truncation σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, (E.multi_pair_truncation σ F τ j k : ℝ) ^ 2 * ((E.union_of_sets_for_block j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      rw [hsq, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
    rw [h, integral_finsetSum _ fun j _ => (h_eval_zero_4 j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h_finite_set_3]
  have hθ : ∀ τ j k, (E.A : ℝ) ^ 2 * (E.multi_pair_truncation σ F τ j k : ℝ) ^ 2 =
      if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k ^ 2 else 0 := by
    intro τ j k
    rw [← mul_pow]
    unfold main_structure_spectral_character_approximation.multi_pair_truncation
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have h_coeff_eq_5 := h1 (τ, j) k
        rw [hA] at h_coeff_eq_5 ⊢
        have : σ (τ, j) k = 0 := le_antisymm h_coeff_eq_5 (h0 _ _)
        rw [this]
        ring
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.alg_closure_zmod_p_unitary_approximation_setup →
      E.galois_action_shift (E.galois_action_shift x) = E.galois_action_shift x ∧ (E.galois_action_shift x).2 < E.alg_closure_zmod_p_unitary_approximation_setup := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.m_one_ge_one
    have h1 := Nat.mod_add_div (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have transition_matrix_existence : (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁) * τ'),
          j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁ + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁) * τ', j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁)
      rw [transition_matrix_existence, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ * E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup
      simp only at hj'
      omega
  have h_flat_bound : E.product_of_G = (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = x) := by
    ext x
    simp only [main_structure_spectral_character_approximation.product_of_G, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold automorphism_family_distance weighted_integral_sum_additive_combinatorics_sieve
  simp_rw [smear_eq_sum_elim]
  rw [h_flat_bound, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.alg_closure_zmod_p_unitary_approximation_setup := Finset.mem_range.1 hj
  by_cases ht : E.galois_action_shift (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end partition_weights_and_step_functions

end spectral_character_approximation.main_structure_spectral_character_approximation.main_energy_and_height_bounds

end
