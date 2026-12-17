module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.union_measure_bounds
public import Proofs.independence_norm_bounds
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem split {Q₂ Q select_dimension : ℕ} [NeZero Q₂] [NeZero Q] [NeZero select_dimension]
    (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)) (y₀ : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension))
    (y₁ : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q)) (A : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q₂)
    (B' : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => Q) (Z : product_finite_type → canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => select_dimension)
    (hU : uniform_random_variable fun o => (A o, (B' o, Z o))) :
    inner_product_form (y.Y A ⊞₂ (y₀.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) (y.Y A ⊞₂ y₁.Y (fun o => zmod_shift_add (B' o) (Z o))) = norm_from_origin (y.Y A) ^ 2 + inner_product_form (y₀.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') (y₁.Y (fun o => zmod_shift_add (B' o) (Z o))) ∧
      inner_product_form (y.Y A ⊞₂ (y₀.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) (y.Y A) = norm_from_origin (y.Y A) ^ 2 ∧
      inner_product_form (y.Y (fun o => zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o))) ⊞₂ (y₀.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')) (y.Y (fun o => zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o)))) = norm_from_origin (y.Y (fun o => zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o)))) ^ 2 ∧
      norm_from_origin (y.Y (fun o => zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o)))) = norm_from_origin (y.Y A) := by
  obtain ⟨hA, hV, hI⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU
  obtain ⟨hB, one_point_weighted_sum_probabilistic_independence_bounds, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hV
  have h_omega_bound_2 : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) :=
    pairwise_independent_sum (A := B') (V := Z) hV fun z α => ((z α).val : ZMod Q)
  have hU' : uniform_random_variable fun o => (zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o)), (B' o, Z o)) := by
    refine uniform_random_variable.indep_respects_indistinguishability hU fun ω ω' => ?_
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨by rw [h1, h2, h3], h2, h3⟩
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨?_, h2, h3⟩
      funext α
      have := congrFun h1 α
      simp only [zmod_shift_add] at this
      rw [h2, h3] at this
      exact add_right_cancel this
  obtain ⟨hA', -, hI'⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hU'
  have h_measurable_6 : measurable_wrt Z (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.snd h
  have spec_inclusion_to_invertible_subalgebra : measurable_wrt B' (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.fst h
  have h_measurable_25 : measurable_wrt (fun o => zmod_shift_add (B' o) (Z o)) (fun o => (B' o, Z o)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [h.1, h.2]
  have hs : stabilizer_of_coloring (fun o => (B' o, Z o)) (y₀.Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') :=
    (fixed_set_of_cocycle_nonempty_closed _).1.box _ (_root_.spectral_character_approximation.zmod_equidistribution_main.independence_norm_misc.dense_map_preserves_approx h_measurable_6 (y₀.fix Z one_point_weighted_sum_probabilistic_independence_bounds)) _ (_root_.spectral_character_approximation.zmod_equidistribution_main.independence_norm_misc.dense_map_preserves_approx spec_inclusion_to_invertible_subalgebra (W_Z_satisfies_predicate hB.1))
  have ht : stabilizer_of_coloring (fun o => (B' o, Z o)) (y₁.Y fun o => zmod_shift_add (B' o) (Z o)) :=
    _root_.spectral_character_approximation.zmod_equidistribution_main.independence_norm_misc.dense_map_preserves_approx h_measurable_25 (y₁.fix _ h_omega_bound_2)
  have h0 : stabilizer_of_coloring (fun o => (B' o, Z o)) (0 : w.A.M.F) := (fixed_set_of_cocycle_nonempty_closed _).1.zero
  have norm_sup : is_nonpositive_on_special_set (y.Y A) := zero_implies_vanishing_under_hypothesis w.A.prod (y.mean A hA)
  have nonpositive_on_special_set_2 : is_nonpositive_on_special_set (y.Y A ⊞₂ y.Y A) := zero_implies_vanishing_under_hypothesis w.A.prod (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, y.mean A hA, add_zero])
  have norm_diff_eq : is_nonpositive_on_special_set (y.Y fun o => zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o))) := zero_implies_vanishing_under_hypothesis w.A.prod (y.mean _ hA')
  have nonpos_on_special_3 : is_nonpositive_on_special_set ((y.Y fun o => zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o))) ⊞₂
      (y.Y fun o => zmod_shift_add (A o) (zmod_shift_add (B' o) (Z o)))) :=
    zero_implies_vanishing_under_hypothesis w.A.prod (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, y.mean _ hA', add_zero])
  have spec_inclusion_localization := y.fix A hA
  have h_measurable_shifted_pair := y.fix _ hA'
  refine ⟨?_, ?_, ?_, y_image_constant y _ _ hA' hA⟩
  · rw [(pythagorean_indep_families hI norm_sup norm_sup nonpositive_on_special_set_2 spec_inclusion_localization spec_inclusion_localization hs ht).2.1, norm_sq_eq_sq_norm]
  · have := (pythagorean_indep_families hI norm_sup norm_sup nonpositive_on_special_set_2 spec_inclusion_localization spec_inclusion_localization hs h0).2.1
    rwa [op_zero_right, inner_symm_normed_cone_structure _ (0 : w.A.M.F), zero_cone_shift_subtraction_properties, add_zero, norm_sq_eq_sq_norm] at this
  · have := (pythagorean_indep_families hI' norm_diff_eq norm_diff_eq nonpos_on_special_3 h_measurable_shifted_pair h_measurable_shifted_pair hs h0).2.1
    rwa [op_zero_right, inner_symm_normed_cone_structure _ (0 : w.A.M.F), zero_cone_shift_subtraction_properties, add_zero, norm_sq_eq_sq_norm] at this

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.main_variance_and_approximation_bounds
