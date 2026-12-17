module

public import Proofs.iterated_sequence_build
public import Proofs.galois_field_decomposition
public import Proofs.exponential_threshold_sequence_2
public import Proofs.diophantine_approximation_bounds_3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace partition_fiber_structure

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

open Classical in
def restrict_to_fixed_pairs (E : main_structure_spectral_character_approximation L) (f : quotient_valid_sections L) : quotient_valid_sections L := fun τ j =>
  if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) then E.fiber_sum f (τ, j) else 0

open Classical in
theorem aux_val_case_split (E : main_structure_spectral_character_approximation L) (f : quotient_valid_sections L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    restrict_to_fixed_pairs E f τ j = if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) then E.fiber_sum f (τ, j) else 0 := rfl

theorem aux_val_upper_bound (E : main_structure_spectral_character_approximation L) {f : quotient_valid_sections L} {F : ℕ} (hF : ∀ V, E.fiber_sum f V ≤ F) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    restrict_to_fixed_pairs E f τ j ≤ F := by
  rw [aux_val_case_split]
  split_ifs
  · exact hF _
  · exact Nat.zero_le _

theorem aux_val_pair_decompose (E : main_structure_spectral_character_approximation L) (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.fiber_sum (restrict_to_fixed_pairs E f) V = restrict_to_fixed_pairs E f V.1 V.2 := by
  classical
  unfold main_structure_spectral_character_approximation.fiber_sum
  refine Finset.sum_eq_single V (fun b hb kernel_nonzero_2 => ?_) (fun hV => ?_)
  · rw [Finset.mem_filter] at hb
    rw [aux_val_case_split, if_neg]
    rintro ⟨_, ht⟩
    have ht' : E.galois_action_shift b = b := ht
    exact kernel_nonzero_2 (ht'.symm.trans hb.2)
  · rw [aux_val_case_split, if_neg]
    rintro ⟨hj, ht⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hj⟩, ht⟩)

theorem main_ineq_with_aux (E : main_structure_spectral_character_approximation L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} {f : quotient_valid_sections L} (r : ℕ)
    (hσ1 : ∀ V ∈ E.product_of_G, ∀ k, σ V k ≤ E.A) (h_sigma_exists : ∀ V ∈ E.product_of_G, ∀ k, E.fiber_sum f V ≤ k → σ V k = 0)
    (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : E.weighted_step_function (E.multi_pair_truncation σ r) τ k μ ≤ E.mk_word (restrict_to_fixed_pairs E f) τ k μ := by
  classical
  simp only [main_structure_spectral_character_approximation.weighted_step_function, main_structure_spectral_character_approximation.mk_word]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < restrict_to_fixed_pairs E f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (weight_bounded_by_one_partition_fiber_structure E r hσ1 τ j k)
  · rw [if_neg hk]
    have h0 : E.multi_pair_truncation σ r τ j k = 0 := by
      rw [weight_def_unfold]
      split_ifs with hc
      · rw [aux_val_case_split, if_pos ⟨hc.1, hc.2.1⟩, not_lt] at hk
        rw [h_sigma_exists _ (fixed_pair_in_index_set E hc.1 hc.2.1) k hk, zero_div, Real.toNNReal_zero]
      · rfl
    rw [h0, zero_mul]

end partition_fiber_structure

open partition_fiber_structure in
theorem main_existence_result_diophantine_approximation_main_10 (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → quotient_valid_sections L) (n m F : ℕ) (Λ : ℝ), E.good_family_conditions_diophantine_approximation_main_10 f n m F Λ →
      bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (E.multi_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F)) ∧
        E.closeness_condition m F (E.Z ^ k)⁻¹ (E.weighted_step_function (E.multi_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F)) := by
  intro k
  obtain ⟨c, hc⟩ := diophantine_approximation_existence_diophantine_approximation_main_10 hH k
  refine ⟨c, fun E hE ι _ _ f n m F Λ h => ?_⟩
  have h_sigma_2 : ∀ V ∈ E.product_of_G, ∀ j, E.build_sequence_diophantine_approximation_main_10 (sum_family f) V j ≤ E.A := fun V hV j =>
    (E.sum_bound_by_f_times_Lambda h hV j).trans h.h_field_bound_2
  have h_antitone_sequence : ∀ V ∈ E.product_of_G, Antitone (E.build_sequence_diophantine_approximation_main_10 (sum_family f) V) := fun V hV =>
    (E.antitone_and_nonneg (sum_family f) hV).1
  have h_sigma_exists : ∀ V ∈ E.product_of_G, ∀ j, E.fiber_sum (sum_family f) V ≤ j → E.build_sequence_diophantine_approximation_main_10 (sum_family f) V j = 0 :=
    fun V hV j hj => E.value_zero_beyond_threshold (sum_family f) hV hj
  have hon : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (E.multi_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F)) :=
    step_function_family_is_simple E (weight_bounded_by_one_partition_fiber_structure E F h_sigma_2) (weight_antitone_in_k E F h_antitone_sequence)
      (fun τ j k' hk' => weight_vanishes_beyond_r E _ (h.h_f_le_m.trans hk') τ j)
  refine ⟨hon, ?_⟩
  have hm1 : 1 ≤ m := h.n_at_least_one.trans h.n_le_m
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have ext_2 : (F : ℝ) ≤ E.Z ^ 3 := by
    calc (F : ℝ) ≤ m := by exact_mod_cast h.h_f_le_m
      _ ≤ E.Z := h.m_le_z
      _ ≤ E.Z ^ 3 := le_self_pow₀ jac_det_field (by norm_num)
  refine hc E hE m F _ (restrict_to_fixed_pairs E (sum_family f)) hm1 h.m_le_z h.m_leq_D_n ext_2 (fun τ j => ?_) hon
    (fun τ k' μ => main_ineq_with_aux E F h_sigma_2 h_sigma_exists τ k' μ) (fun V => ?_)
  · exact (aux_val_upper_bound E h.flat_sum_bounded_by_M τ j).trans h.h_f_le_m
  · rw [aux_val_pair_decompose]
    exact aux_val_upper_bound E h.flat_sum_bounded_by_M V.1 V.2

end spectral_character_approximation.main_structure_spectral_character_approximation

end
