module

public import Proofs.spectral_approximation_main
public import Proofs.eigenvalue_disjointness
public import Proofs.crt_independence_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation.eigenvalue_support_properties

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : main_structure_spectral_character_approximation L)

open Classical in
def restrict_to_finset_approximation_existence_and_bounds (f : quotient_valid_sections L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : quotient_valid_sections L :=
  fun τ j => if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) ∈ A then f τ j else 0

def single_index_restrict (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) : quotient_valid_sections L := restrict_to_finset_approximation_existence_and_bounds E f {V}

open Classical in
def restrict_triple_to_finset (v : weight_function_type L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : weight_function_type L :=
  fun τ j k => if E.galois_action_shift (τ, j) ∈ A then v τ j k else 0

theorem single_restrict_eq_component (v : weight_function_type L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    restrict_triple_to_finset E v {V} = E.fiber_restriction v V := by
  funext τ j k
  simp only [restrict_triple_to_finset, main_structure_spectral_character_approximation.fiber_restriction]
  by_cases hV : E.galois_action_shift (τ, j) = V
  · rw [if_pos (Finset.mem_singleton.2 hV), if_pos hV]
  · rw [if_neg (fun h => hV (Finset.mem_singleton.1 h)), if_neg hV]

theorem sum_preserved_under_full_restrict (v : weight_function_type L) : E.weighted_step_function (restrict_triple_to_finset E v E.product_of_G) = E.weighted_step_function v := by
  funext τ k μ
  unfold main_structure_spectral_character_approximation.weighted_step_function
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [restrict_triple_to_finset]
  rw [if_pos (fixed_pair_in_index_set E τ (Finset.mem_range.1 hj))]

open Classical in
theorem sum_additivity_on_insert (v : weight_function_type L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.weighted_step_function (restrict_triple_to_finset E v (insert V A)) = E.weighted_step_function (restrict_triple_to_finset E v A) + E.weighted_step_function (E.fiber_restriction v V) := by
  funext τ k μ
  simp only [Pi.add_apply, main_structure_spectral_character_approximation.weighted_step_function]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [restrict_triple_to_finset, main_structure_spectral_character_approximation.fiber_restriction, Finset.mem_insert]
  by_cases h1 : E.galois_action_shift (τ, j) = V
  · have h2 : E.galois_action_shift (τ, j) ∉ A := h1 ▸ hV
    rw [if_pos (Or.inl h1), if_neg h2, if_pos h1, zero_mul, zero_add]
  · by_cases h2 : E.galois_action_shift (τ, j) ∈ A
    · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1, zero_mul, add_zero]
    · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h2, if_neg h1, zero_mul, zero_add]

theorem sum_decomposition_approximation_existence_and_bounds (v : weight_function_type L) : E.weighted_step_function v = ∑ V ∈ E.product_of_G, E.weighted_step_function (E.fiber_restriction v V) := by
  classical
  funext τ k μ
  simp only [Finset.sum_apply, main_structure_spectral_character_approximation.weighted_step_function, main_structure_spectral_character_approximation.fiber_restriction]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (fixed_pair_in_index_set E τ (Finset.mem_range.1 hj))]

theorem bound_preserved_under_restriction {v : weight_function_type L} {f : quotient_valid_sections L} (h : ∀ τ k μ, E.weighted_step_function v τ k μ ≤ E.mk_word f τ k μ)
    (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.weighted_step_function (restrict_triple_to_finset E v A) τ k μ ≤ E.mk_word (restrict_to_finset_approximation_existence_and_bounds E f A) τ k μ := by
  by_cases hμ : ∃ ring_int_embedding < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block ring_int_embedding
  · obtain ⟨ring_int_embedding, hj0, h0⟩ := hμ
    have boolean_component_weight := h τ k μ
    rw [v_on_eigenvalue_support E _ hj0 h0, f_on_eigenvalue_support E _ hj0 h0] at boolean_component_weight
    rw [v_on_eigenvalue_support E _ hj0 h0, f_on_eigenvalue_support E _ hj0 h0]
    simp only [restrict_triple_to_finset]
    by_cases hA : E.galois_action_shift (τ, ring_int_embedding) ∈ A
    · have hc : restrict_to_finset_approximation_existence_and_bounds E f A τ ring_int_embedding = f τ ring_int_embedding := by
        simp only [restrict_to_finset_approximation_existence_and_bounds]
        exact if_pos ⟨hj0, hA⟩
      rw [if_pos hA, hc]
      exact boolean_component_weight
    · rw [if_neg hA]
      exact zero_le
  · push_neg at hμ
    rw [v_off_eigenvalue_support_zero E _ hμ]
    exact zero_le

theorem smoothness_preserved_under_restriction {m : ℕ} {v : weight_function_type L} (h : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function v)) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :
    bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function (restrict_triple_to_finset E v A)) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, ha, hz⟩, ⟨hc, ho⟩, h1⟩ := h τ
  classical
  set S : Set ℝ := ⋃ j ∈ (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun j => E.galois_action_shift (τ, j) ∈ A), E.union_of_sets_for_block j with hS
  have local_smoothness : MeasurableSet S := Finset.measurableSet_biUnion _ fun j _ => eigenvalues_measurable E j
  have kernel_in_ideal : ∀ {ring_int_embedding : ℕ} {μ : ℝ}, ring_int_embedding < E.alg_closure_zmod_p_unitary_approximation_setup → μ ∈ E.union_of_sets_for_block ring_int_embedding → (μ ∈ S ↔ E.galois_action_shift (τ, ring_int_embedding) ∈ A) := by
    intro ring_int_embedding μ hj0 h0
    rw [hS, Set.mem_iUnion₂]
    constructor
    · rintro ⟨j, hj, log_height_bound_2⟩
      have h_is_integral_2 := (Finset.mem_filter.1 hj).2
      by_cases j_eq_j_prime : j = ring_int_embedding
      · exact j_eq_j_prime ▸ h_is_integral_2
      · exact (eigenvalues_disjoint E j_eq_j_prime log_height_bound_2 h0).elim
    · intro hA
      exact ⟨ring_int_embedding, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj0, hA⟩, h0⟩
  have key : ∀ k, E.weighted_step_function (restrict_triple_to_finset E v A) τ k = S.indicator (E.weighted_step_function v τ k) := by
    intro k
    funext μ
    by_cases hμ : ∃ ring_int_embedding < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block ring_int_embedding
    · obtain ⟨ring_int_embedding, hj0, h0⟩ := hμ
      rw [v_on_eigenvalue_support E _ hj0 h0]
      simp only [restrict_triple_to_finset]
      by_cases hA : E.galois_action_shift (τ, ring_int_embedding) ∈ A
      · rw [if_pos hA, Set.indicator_of_mem ((kernel_in_ideal hj0 h0).2 hA), v_on_eigenvalue_support E _ hj0 h0]
      · rw [if_neg hA, Set.indicator_of_notMem (fun hm' => hA ((kernel_in_ideal hj0 h0).1 hm'))]
    · push_neg at hμ
      rw [v_off_eigenvalue_support_zero E _ hμ]
      by_cases hS' : μ ∈ S
      · rw [Set.indicator_of_mem hS', v_off_eigenvalue_support_zero E _ hμ]
      · rw [Set.indicator_of_notMem hS']
  have hle : ∀ k μ, E.weighted_step_function (restrict_triple_to_finset E v A) τ k μ ≤ E.weighted_step_function v τ k μ := by
    intro k μ
    rw [key]
    exact Set.indicator_le_self S _ μ
  refine ⟨⟨fun k => ?_, ⟨B, fun k μ => (hle k μ).trans (hB k μ)⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · rw [key]
    exact (hm k).indicator local_smoothness
  · rw [key, key]
    exact Set.indicator_le_indicator (ha k μ)
  · rw [key, hz k hk, Set.indicator_zero']
  · intro k i hi μ hμ μ' hμ'
    rw [key]
    have hiff : μ ∈ S ↔ μ' ∈ S := by
      rw [hS, Set.mem_iUnion₂, Set.mem_iUnion₂]
      simp only [eigenvalue_membership_iff_index_membership E hμ, eigenvalue_membership_iff_index_membership E hμ']
    by_cases h_mem_filter_3 : μ ∈ S
    · rw [Set.indicator_of_mem h_mem_filter_3, Set.indicator_of_mem (hiff.1 h_mem_filter_3)]
      exact hc k i hi μ hμ μ' hμ'
    · rw [Set.indicator_of_notMem h_mem_filter_3, Set.indicator_of_notMem (fun h' => h_mem_filter_3 (hiff.2 h'))]
  · intro k μ hμ
    have h0 := ho k μ hμ
    rw [key]
    by_cases h_mem_filter_3 : μ ∈ S
    · rw [Set.indicator_of_mem h_mem_filter_3, h0]
    · rw [Set.indicator_of_notMem h_mem_filter_3]

theorem bounded_implies_smooth_approximation_existence_and_bounds {m : ℕ} {f : quotient_valid_sections L} (h : ∀ τ j, f τ j ≤ m) : bounded_measurable_function.is_pull_family E.g m (E.mk_word f) := by
  intro τ
  have hle : ∀ k μ, E.mk_word f τ k μ ≤ 1 := by
    intro k μ
    by_cases hμ : ∃ ring_int_embedding < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block ring_int_embedding
    · obtain ⟨ring_int_embedding, hj0, h0⟩ := hμ
      rw [f_on_eigenvalue_support E _ hj0 h0]
      split_ifs
      · exact le_refl _
      · exact zero_le
    · push_neg at hμ
      rw [f_off_eigenvalue_support_zero E _ hμ]
      exact zero_le
  refine ⟨⟨fun k => ?_, ⟨1, hle⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩, hle⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, if k < f τ j then (E.union_of_sets_for_block j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hk : k < f τ j
    · simp only [hk, if_true]
      exact measurable_const.indicator (eigenvalues_measurable E j)
    · simp only [hk, if_false]
      exact measurable_const
  · simp only [main_structure_spectral_character_approximation.mk_word]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : k + 1 < f τ j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      exact zero_le
  · funext μ
    simp only [main_structure_spectral_character_approximation.mk_word, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := h τ j
    rw [if_neg (by omega)]
  · intro k i hi μ hμ μ' hμ'
    simp only [main_structure_spectral_character_approximation.mk_word]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ∈ E.index_block j
    · rw [Set.indicator_of_mem ((eigenvalue_membership_iff_index_membership E hμ).2 hij),
        Set.indicator_of_mem ((eigenvalue_membership_iff_index_membership E hμ').2 hij), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (fun h' => hij ((eigenvalue_membership_iff_index_membership E hμ).1 h')),
        Set.indicator_of_notMem (fun h' => hij ((eigenvalue_membership_iff_index_membership E hμ').1 h'))]
  · intro k μ hμ
    refine f_off_eigenvalue_support_zero E _ fun j hj hmem => ?_
    simp only [main_structure_spectral_character_approximation.union_of_sets_for_block, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, hμt⟩ := hmem
    exact hμ t (index_bounded_by_K E ht hj) hμt

open Classical in
theorem bounded_vanishing_implies_approximation {m : ℕ} {f : quotient_valid_sections L} (h : ∀ τ j, f τ j ≤ m) (h0 : ∀ τ j, E.alg_closure_zmod_p_unitary_approximation_setup ≤ j → f τ j = 0) :
    E.filtration_data_field_galois_approximation m (E.total_index_sum f) f := by
  suffices H : ∀ (n : ℕ) (f : quotient_valid_sections L), (∀ τ j, f τ j ≤ m) → (∀ τ j, E.alg_closure_zmod_p_unitary_approximation_setup ≤ j → f τ j = 0) →
      E.total_index_sum f = n → E.filtration_data_field_galois_approximation m n f from H _ f h h0 rfl
  intro n
  induction n with
  | zero =>
    intro f hm hz ht
    have hf : f = 0 := by
      funext τ j
      by_cases hj : j < E.alg_closure_zmod_p_unitary_approximation_setup
      · have h1 := (Finset.sum_eq_zero_iff.1 ht) τ (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff.1 h1) j (Finset.mem_range.2 hj)
      · exact hz τ j (not_lt.1 hj)
    exact ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ τ j => Nat.zero_le _⟩, hf.symm⟩
  | succ n ih =>
    intro f hm hz ht
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ 0 < f τ j := by
      by_contra kernel_nonzero_2
      push_neg at kernel_nonzero_2
      have : E.total_index_sum f = 0 := Finset.sum_eq_zero fun τ _ =>
        Finset.sum_eq_zero fun j hj => Nat.le_zero.1 (kernel_nonzero_2 τ j (Finset.mem_range.1 hj))
      omega
    have h_update_sum := update_sum_identity E f τ hj (f τ j - 1)
    set f' : quotient_valid_sections L := Function.update f τ (Function.update (f τ) j (f τ j - 1)) with hf'
    have hle : ∀ τ' j', f' τ' j' ≤ f τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2
          simp [hf']
        · simp [hf', Function.update_of_ne h2]
      · simp [hf', Function.update_of_ne h1]
    have h_sum_bound_15 : E.total_index_sum f' = n := by omega
    obtain ⟨F', hF', h_ind_result⟩ := ih f' (fun τ' j' => (hle τ' j').trans (hm τ' j'))
      (fun τ' j' hj' => Nat.eq_zero_of_le_zero ((hle τ' j').trans (hz τ' j' hj').le)) h_sum_bound_15
    refine ⟨fun i => if i = n + 1 then f else F' i, ⟨?_, fun i hi => ?_, fun i hi τ' j' => ?_⟩, if_pos rfl⟩
    · show (if (0 : ℕ) = n + 1 then f else F' 0) = 0
      rw [if_neg (show ¬ (0 : ℕ) = n + 1 by omega)]
      exact hF'.1
    · by_cases opaque_X_property_from_group_data : i = n
      · refine ⟨τ, j, hj, ?_⟩
        dsimp only
        rw [if_pos (show i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega), opaque_X_property_from_group_data, h_ind_result]
        simp [hf', Nat.sub_add_cancel hpos]
      · dsimp only
        rw [if_neg (show ¬ i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega)]
        exact hF'.2.1 i (by omega)
    · dsimp only
      by_cases opaque_X_property_from_group_data : i = n + 1
      · rw [if_pos opaque_X_property_from_group_data]
        exact hm τ' j'
      · rw [if_neg opaque_X_property_from_group_data]
        exact hF'.2.2 i (by omega) τ' j'

theorem single_restrict_eq_single_component (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.total_index_sum (single_index_restrict E f V) = E.fiber_sum f V := by
  unfold main_structure_spectral_character_approximation.total_index_sum main_structure_spectral_character_approximation.fiber_sum single_index_restrict restrict_to_finset_approximation_existence_and_bounds
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
  by_cases hV : E.galois_action_shift (τ, j) = V
  · rw [if_pos ⟨Finset.mem_range.1 hj, Finset.mem_singleton.2 hV⟩, if_pos hV]
  · rw [if_neg (fun hc => hV (Finset.mem_singleton.1 hc.2)), if_neg hV]

theorem disjoint_support_product (f f' : quotient_valid_sections L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.distinct_indexed_pairs (restrict_to_finset_approximation_existence_and_bounds E f A) (single_index_restrict E f' V) := by
  intro x y _ _ hfx hfy hxy
  simp only [single_index_restrict, restrict_to_finset_approximation_existence_and_bounds] at hfx hfy
  have hA : E.galois_action_shift (x.1, x.2) ∈ A := by
    by_contra hn
    exact hfx (by rw [if_neg (fun hc => hn hc.2)])
  have hV' : E.galois_action_shift (y.1, y.2) = V := by
    by_contra hn
    exact hfy (by rw [if_neg (fun hc => hn (Finset.mem_singleton.1 hc.2))])
  simp only [Prod.mk.eta] at hA hV'
  rw [hxy, hV'] at hA
  exact hV hA

theorem aggregate_bound_cubic {m : ℕ} {f : quotient_valid_sections L} (hm : (m : ℝ) ≤ E.Z) (h : ∀ τ j, f τ j ≤ m) :
    (E.total_index_sum f : ℝ) ≤ E.Z ^ 3 / 4 := by
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have h1 : E.total_index_sum f ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.alg_closure_zmod_p_unitary_approximation_setup * m) := by
    unfold main_structure_spectral_character_approximation.total_index_sum
    calc ∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, f τ j ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, m :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => h τ j
      _ = _ := by simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : (E.total_index_sum f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) * m) := by exact_mod_cast h1
  have hd := automorphism_count_bound E
  have hK := index_threshold_bound E
  calc (E.total_index_sum f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) * m) := h2
    _ ≤ (E.Z / 4) * ((E.Z / 2) * E.Z) := by gcongr
    _ ≤ E.Z ^ 3 / 4 := by
      rw [show E.Z / 4 * (E.Z / 2 * E.Z) = E.Z ^ 3 / 8 by ring]
      linarith [pow_nonneg h_z_nonneg 3]

theorem card_bound_by_z_squared : (E.product_of_G.card : ℝ) ≤ E.Z ^ 2 := by
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have h1 : E.product_of_G.card ≤ Fintype.card (L ≃ₐ[ℚ] L) * E.alg_closure_zmod_p_unitary_approximation_setup := by
    classical
    unfold main_structure_spectral_character_approximation.product_of_G
    exact Finset.card_image_le.trans (le_of_eq (by simp [Finset.card_product]))
  have h2 : (E.product_of_G.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast h1
  have hd := automorphism_count_bound E
  have hK := index_threshold_bound E
  calc (E.product_of_G.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.alg_closure_zmod_p_unitary_approximation_setup := h2
    _ ≤ (E.Z / 4) * (E.Z / 2) := by gcongr
    _ ≤ E.Z ^ 2 := by nlinarith

theorem monotone_top {m r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top) :
    E.good_norm_condition m r E.top := by
  refine ⟨hY, ?_, Or.inr rfl⟩
  have ratio_eq_first_third := upsilon_bound E
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := by linarith
  have hc : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have a2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a3 : E.Z * 10000 ≤ E.Z ^ 3 := by nlinarith
    have ackermann_bound_by_A := mul_le_mul_of_nonneg_left a2 (pow_nonneg h_z_nonneg 3)
    have : ((r + 2 * E.υ : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      nlinarith
    exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))
  show E.P ^ r * E.Υ ^ 2 ≤ E.top
  unfold main_structure_spectral_character_approximation.Υ main_structure_spectral_character_approximation.top
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right E.p.1.P.prop.pos (by omega)

theorem invariance_under_pairing {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : product_finite_type → vec_mod_q E.w.D E.top)
    (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) : E.lift_to_power r (E.lift_top_mod_p_pow_r r X H) = E.lift_to_power r X := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (cubic_implies_nat_ceil_bound E hr)
  have e : ∀ n : ℕ, ((n % E.top : ℕ) : ZMod (E.P ^ r)) = (n : ZMod (E.P ^ r)) :=
    fun n => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd)
  funext o j
  rw [is_zmod_reduction E r (E.lift_top_mod_p_pow_r r X H)]
  simp only [main_structure_spectral_character_approximation.lift_top_mod_p_pow_r]
  rw [ZMod.val_natCast, e, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem satisfies_crt_lift_independence_preservation {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : product_finite_type → vec_mod_q E.w.D E.top)
    (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (h : uniform_random_variable (fun o => (X o, H o))) : uniform_random_variable (E.lift_top_mod_p_pow_r r X H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := top_eq_g_smul E hr
  have threshold_bound_indexing_construction := preservation_under E hr X H h
  obtain ⟨hu, -⟩ := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.lift_top_mod_p_pow_r (E.lift_to_power r X) H threshold_bound_indexing_construction
  have key : ∀ (N : ℕ) [NeZero N], N = E.P ^ r * E.complement_power r →
      uniform_random_variable (fun o (j : E.w.D) => ((((E.lift_to_power r X o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    convert hu
  exact key E.top htop

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_existence_and_bounds

end

