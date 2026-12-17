module

public import Proofs.weighted_sum_distributivity
public import Proofs.measurable_partition_fiber
public import Proofs.index_restriction_decomposition
public import Proofs.eigenvalue_disjointness
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.height_bound_constants

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.embedding_indicator_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Defs

variable {E : main_structure_spectral_character_approximation L}

open Classical in
def restricted_function (F : E.construction_parameters_structure) : quotient_valid_sections L :=
  fun τ' j => if j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def decompose_F (F : E.construction_parameters_structure) : quotient_valid_sections L := single_embedding_indicator F.τ F.i F.f + single_embedding_indicator F.V.1 F.V.2 F.r

end Defs

section Lemmas

variable {E : main_structure_spectral_character_approximation L}

theorem idempotent_embedding_indicator_decomposition (x : (L ≃ₐ[ℚ] L) × ℕ) : E.galois_action_shift (E.galois_action_shift x) = E.galois_action_shift x := by
  have hm : 0 < E.m₁ := E.m_one_ge_one
  have hq : (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (E.galois_action_shift x).2) / E.m₁ = 0 := by
    show (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (x.2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.galois_action_shift (E.galois_action_shift x) = (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (E.galois_action_shift x).2) / E.m₁) * (E.galois_action_shift x).1,
    (E.galois_action_shift x).2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (E.galois_action_shift x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem F_index_lt_V_index (F : E.construction_parameters_structure) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.m_one_ge_one
  have hq : 0 < (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.relfinrank_bounded_by_prime; omega) hm
  show F.i < F.i + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem condition_holds_embedding_indicator_decomposition (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.c := by
  unfold construction_parameters_structure.c
  refine main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_bounded_by_one_partition_fiber_structure E F.r (fun _ _ k => F.filtration_bound k) τ j k
  · split_ifs
    · exact le_rfl
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_antitone_in_k E F.r (fun _ _ => F.sigma_antitone) τ j k
  · split_ifs
    · rfl
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_vanishes_beyond_r E _ (F.r_le.trans hk) τ j

theorem bounded_by_r_embedding_indicator_decomposition_2 (F : E.construction_parameters_structure) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : restricted_function F τ j ≤ F.r := by
  unfold restricted_function
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem bounded_by_r_embedding_indicator_decomposition_3 (F : E.construction_parameters_structure) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : decompose_F F τ j ≤ F.r := by
  have hV := F_index_lt_V_index F
  have hf := F.f_eval_valuation_le_one
  simp only [decompose_F, Pi.add_apply, single_embedding_indicator]
  split_ifs with h1 h2 h2
  · exfalso
    have e1 := h1.2
    have e2 := h2.2
    omega
  · omega
  · omega
  · omega

theorem c_bounded_by_torsion_free_submodule_of_transform (F : E.construction_parameters_structure) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    F.c τ k μ ≤ E.mk_word (restricted_function F) τ k μ := by
  simp only [construction_parameters_structure.c, main_structure_spectral_character_approximation.weighted_step_function, main_structure_spectral_character_approximation.mk_word]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hV : (τ, j) = F.V
  · rw [if_pos hV, zero_mul]
    split_ifs
    · exact zero_le
    · exact le_rfl
  · rw [if_neg hV]
    by_cases hc : j < E.alg_closure_zmod_p_unitary_approximation_setup ∧ E.galois_action_shift (τ, j) = (τ, j) ∧ k < F.r
    · have hg : restricted_function F τ j = F.r := by
        unfold restricted_function
        rw [if_pos ⟨hc.1, hc.2.1, hV⟩]
      rw [if_pos (by rw [hg]; exact hc.2.2)]
      exact (mul_le_mul_of_nonneg_right
        (main_energy_and_height_bounds.partition_weights_and_step_functions.weight_bounded_by_one_partition_fiber_structure E F.r (fun _ _ k => F.filtration_bound k) τ j k)
        (zero_le)).trans_eq (one_mul _)
    · rw [main_energy_and_height_bounds.partition_weights_and_step_functions.weight_def_unfold, if_neg hc, zero_mul]
      exact zero_le

theorem distinct_indexed_pairs_holds_for_transforms (F : E.construction_parameters_structure) : E.distinct_indexed_pairs (decompose_F F) (restricted_function F) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ _ _ hfx hgy
  have hy : E.galois_action_shift (c, d) = (c, d) ∧ (c, d) ≠ F.V := by
    unfold restricted_function at hgy
    split_ifs at hgy with h
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd rfl hgy
  have hx : E.galois_action_shift (a, b) = F.V := by
    simp only [decompose_F, Pi.add_apply, single_embedding_indicator] at hfx
    by_cases h1 : a = F.τ ∧ b = F.i
    · rw [h1.1, h1.2]
      rfl
    · rw [if_neg h1, zero_add] at hfx
      split_ifs at hfx with h2
      · have : (a, b) = F.V := Prod.ext h2.1 h2.2
        rw [this]
        exact idempotent_embedding_indicator_decomposition (F.τ, F.i)
      · exact absurd rfl hfx
  rw [hx, hy.1]
  exact fun h => hy.2 h.symm

theorem cardinality_total_bound_of_single_embedding_indicator (E : main_structure_spectral_character_approximation L) (τ₀ : L ≃ₐ[ℚ] L) (i f : ℕ) : E.total_index_sum (single_embedding_indicator τ₀ i f) ≤ f := by
  classical
  unfold main_structure_spectral_character_approximation.total_index_sum single_embedding_indicator
  calc (∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, if τ = τ₀ ∧ j = i then f else 0)
      ≤ ∑ τ, if τ = τ₀ then f else 0 := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h : τ = τ₀
        · rw [if_pos h]
          calc (∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, if τ = τ₀ ∧ j = i then f else 0)
              ≤ ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, if j = i then f else 0 :=
                Finset.sum_le_sum fun j _ => by
                  by_cases hj : j = i
                  · simp [h, hj]
                  · simp [hj]
            _ ≤ f := by
                rw [Finset.sum_ite_eq']
                split_ifs <;> simp
        · simp [h]
    _ ≤ f := by
        rw [Finset.sum_ite_eq']
        simp

theorem le_f_plus_r (F : E.construction_parameters_structure) : E.total_index_sum (decompose_F F) ≤ F.f + F.r := by
  have h1 := cardinality_total_bound_of_single_embedding_indicator E F.τ F.i F.f
  have h2 := cardinality_total_bound_of_single_embedding_indicator E F.V.1 F.V.2 F.r
  have he : E.total_index_sum (decompose_F F) = E.total_index_sum (single_embedding_indicator F.τ F.i F.f) + E.total_index_sum (single_embedding_indicator F.V.1 F.V.2 F.r) := by
    simp only [main_structure_spectral_character_approximation.total_index_sum, decompose_F, Pi.add_apply, Finset.sum_add_distrib]
  omega

theorem le_card_times_r (F : E.construction_parameters_structure) :
    E.total_index_sum (restricted_function F) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.alg_closure_zmod_p_unitary_approximation_setup * F.r) := by
  unfold main_structure_spectral_character_approximation.total_index_sum
  calc (∑ τ, ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, restricted_function F τ j) ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, F.r :=
        Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => bounded_by_r_embedding_indicator_decomposition_2 F τ j
    _ = _ := by simp

theorem le_r (F : E.construction_parameters_structure) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.fiber_sum (restricted_function F) V ≤ F.r := by
  classical
  unfold main_structure_spectral_character_approximation.fiber_sum
  calc (∑ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = V), restricted_function F x.1 x.2)
      ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun x => E.galois_action_shift x = V),
          if V = x then F.r else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := (Finset.mem_filter.mp hx).2
        unfold restricted_function
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have e : E.galois_action_shift x = x := by simpa only [Prod.mk.eta] using h1.2.1
          exact h2 (hx'.symm.trans e)
        · exact Nat.zero_le _
        · exact le_rfl
    _ ≤ F.r := by
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp

theorem fiber_sum_bounded_by_cardinality_total_bound (f : quotient_valid_sections L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.fiber_sum f V ≤ E.total_index_sum f := by
  classical
  unfold main_structure_spectral_character_approximation.fiber_sum main_structure_spectral_character_approximation.total_index_sum
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem parameter_Z_at_least_four (E : main_structure_spectral_character_approximation L) : (4 : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  linarith [eigenvalue_support_properties.automorphism_count_bound E]

end Lemmas

theorem main_combined_bounds_embedding_indicator_decomposition : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    (∀ τ j μ, F.c τ j μ ≤ E.mk_word (restricted_function F) τ j μ) ∧ E.distinct_indexed_pairs (decompose_F F) (restricted_function F) ∧
      (∀ V, E.fiber_sum (decompose_F F) V ≤ 2 * F.r) ∧ (∀ V, E.fiber_sum (restricted_function F) V ≤ 2 * F.r) ∧
      ((E.total_index_sum (decompose_F F) + E.total_index_sum (restricted_function F) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, decompose_F F τ j ≤ F.m) ∧
      ∀ τ j, restricted_function F τ j ≤ F.m := by
  refine ⟨0, fun E _ F => ?_⟩
  have hf := F.f_eval_valuation_le_one
  have hr := F.r_le
  refine ⟨c_bounded_by_torsion_free_submodule_of_transform F, distinct_indexed_pairs_holds_for_transforms F, fun V => ?_, fun V => ?_, ?_, fun τ j => (bounded_by_r_embedding_indicator_decomposition_3 F τ j).trans hr,
    fun τ j => (bounded_by_r_embedding_indicator_decomposition_2 F τ j).trans hr⟩
  · have := (fiber_sum_bounded_by_cardinality_total_bound (decompose_F F) V).trans (le_f_plus_r F)
    omega
  · have := le_r F V
    omega
  · have one_point_weighted_sum_probabilistic_independence_bounds := parameter_Z_at_least_four E
    have hG := eigenvalue_support_properties.automorphism_count_bound E
    have hK := eigenvalue_support_properties.index_threshold_bound E
    have hs := le_f_plus_r F
    have hg := le_card_times_r F
    have witt_map_eq := F.m_le_z
    have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast hr
    have hfR : (F.f : ℝ) ≤ F.r := by exact_mod_cast hf
    have h_rs_bound : (E.total_index_sum (decompose_F F) : ℝ) ≤ F.f + F.r := by exact_mod_cast hs
    have h_g_le_n_3 : (E.total_index_sum (restricted_function F) : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.alg_closure_zmod_p_unitary_approximation_setup * F.r) := by exact_mod_cast hg
    have hr0 : (0 : ℝ) ≤ F.r := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ E.alg_closure_zmod_p_unitary_approximation_setup := Nat.cast_nonneg _
    have hKr : (E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) * F.r ≤ E.Z / 2 * E.Z := mul_le_mul hK (hrR.trans witt_map_eq) hr0 (by linarith)
    have h_card_bound_35 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.alg_closure_zmod_p_unitary_approximation_setup * F.r) ≤ E.Z / 4 * (E.Z / 2 * E.Z) :=
      mul_le_mul hG hKr (mul_nonneg hK0 hr0) (by linarith)
    push_cast
    nlinarith

theorem for_large_Z_power (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    E.closeness_condition F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.closeness_condition F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y := by
  intro k'
  obtain ⟨c, hc⟩ := main_structure_spectral_character_approximation.diophantine_approximation_existence_diophantine_approximation_main_10 hH k'
  refine ⟨c, fun E hE F => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds := parameter_Z_at_least_four E
  have witt_map_eq := F.m_le_z
  have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have radius_bound_2 : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h_lin_indep_3 : (F.r : ℝ) ≤ E.Z := hrR.trans witt_map_eq
    have h3 : 2 * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    push_cast
    linarith
  have hf := F.f_eval_valuation_le_one
  have hr := F.r_le
  constructor
  · exact hc E hE F.m (2 * F.r) _ (restricted_function F) F.m_ge_one F.m_le_z F.m_le_n radius_bound_2
      (fun τ j => (bounded_by_r_embedding_indicator_decomposition_2 F τ j).trans hr) (condition_holds_embedding_indicator_decomposition F) (c_bounded_by_torsion_free_submodule_of_transform F)
      (fun V => (le_r F V).trans (by omega))
  · have not_indep_x : ∀ τ j, single_embedding_indicator F.τ F.i F.f τ j ≤ F.m := fun τ j => by
      simp only [single_embedding_indicator]
      split_ifs
      · omega
      · exact Nat.zero_le _
    have key := hc E hE F.m (2 * F.r) (height_bound_constants.indicator_threshold_def (single_embedding_indicator F.τ F.i F.f)) (single_embedding_indicator F.τ F.i F.f)
      F.m_ge_one F.m_le_z F.m_le_n radius_bound_2 not_indep_x
      (by rw [height_bound_constants.indicator_eq_height_bound_constants]; exact approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E not_indep_x)
      (fun τ j μ => by rw [height_bound_constants.indicator_eq_height_bound_constants])
      (fun V => ((fiber_sum_bounded_by_cardinality_total_bound _ V).trans (cardinality_total_bound_of_single_embedding_indicator E _ _ _)).trans (by omega))
    rw [height_bound_constants.indicator_eq_height_bound_constants] at key
    exact key

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.embedding_indicator_decomposition

end
