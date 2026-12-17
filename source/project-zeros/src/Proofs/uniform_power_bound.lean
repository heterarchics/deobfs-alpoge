module

public import Proofs.field_element_sum_identity
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.filtration_error_terms

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities.uniform_exponent_and_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_uniform_bound_for_all_powers (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ (F : E.filtration_data_diophantine_approximation_main_10) (j : ℕ),
    E.closeness_condition F.m' F.r (E.Z ^ k)⁻¹ (F.e j) := by
  intro k
  obtain ⟨c, hc⟩ := main_structure_spectral_character_approximation.diophantine_approximation_existence_diophantine_approximation_main_10 hH k
  refine ⟨c, fun E hE F j => ?_⟩
  let v : main_structure_spectral_character_approximation.weight_function_type L := fun τ' i' k' =>
    if τ' = F.τ ∧ i' = F.i then (F.α (k' + j) / (E.A : ℝ)).toNNReal else 0
  let f : main_structure_spectral_character_approximation.quotient_valid_sections L := fun τ' i' => if τ' = F.τ ∧ i' = F.i then F.r else 0
  have one_point_weighted_sum_probabilistic_independence_bounds : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hβ : 0 < E.g.β := E.g.beta_pos_x
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [main_structure_spectral_character_approximation.A]
    exact Real.coe_toNNReal _ (mul_pos hβ (lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds)).le
  have h_num_ne_zero : 0 < (E.A : ℝ) := by rw [hA]; exact mul_pos hβ (lt_of_lt_of_le one_pos one_point_weighted_sum_probabilistic_independence_bounds)
  have boolean_component_weight : E.weighted_step_function v = F.e j := by
    funext τ' k' μ
    simp only [main_structure_spectral_character_approximation.weighted_step_function, main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.e, main_structure_spectral_character_approximation.single_automorphism_measure, v]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl, Finset.sum_eq_single_of_mem F.i (Finset.mem_range.2 F.relfinrank_bounded_by_prime)]
      · simp
      · intro b _ hb
        simp [hb]
    · simp [hτ]
  have hm' : 1 ≤ F.m' := le_trans F.m_ge_one F.m_leq_D_n
  rw [← boolean_component_weight]
  refine hc E hE F.m' F.r v f hm' F.m_le_z_2 F.m_le_sc_n ?_ ?_ ?_ ?_ ?_
  · have h1 : (F.r : ℝ) ≤ F.m' := by exact_mod_cast F.r_le
    have h2 : E.Z ≤ E.Z ^ 3 := by
      calc E.Z = E.Z ^ 1 := (pow_one _).symm
        _ ≤ E.Z ^ 3 := pow_le_pow_right₀ one_point_weighted_sum_probabilistic_independence_bounds (by norm_num)
    linarith [F.m_le_z_2]
  · intro τ' i'
    simp only [f]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  · rw [boolean_component_weight]
    exact filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j
  · rw [boolean_component_weight]
    intro τ' k' μ
    simp only [main_structure_spectral_character_approximation.filtration_data_diophantine_approximation_main_10.e, main_structure_spectral_character_approximation.single_automorphism_measure, main_structure_spectral_character_approximation.mk_word]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j' => if k' < f F.τ j' then
        (E.union_of_sets_for_block j').indicator 1 μ else 0) (fun _ _ => zero_le) (Finset.mem_range.2 F.relfinrank_bounded_by_prime))
      simp only [f, and_self, if_true]
      by_cases hk : k' < F.r
      · rw [if_pos hk]
        refine mul_le_of_le_one_left zero_le ?_
        rw [Real.toNNReal_le_one, div_le_one h_num_ne_zero, hA]
        exact le_trans (F.kappa_alpha_le_one _) (F.filtration_bound _)
      · rw [F.alpha_vanishes (k' + j) (by omega)]
        simp
    · rw [if_neg hτ]
      exact zero_le
  · intro V
    unfold main_structure_spectral_character_approximation.fiber_sum
    have hf : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f x.1 x.2 = if x = (F.τ, F.i) then F.r else 0 := by
      intro x
      simp only [f, Prod.ext_iff]
    simp only [hf]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.field_element_decay_and_sum_identities.uniform_exponent_and_approximation_bounds

end
