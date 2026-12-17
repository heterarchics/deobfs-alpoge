module
public import Proofs.convolution_sieve_hypotheses
public import Proofs.mixed_radix_surjection
public import Proofs.entropy_error_term_bounds
public import Proofs.cone_shift_measurable
public import Proofs.norm_bound_sqrt_two_log

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

theorem pair_construction_property (Y N' : ℕ) (i : Fin 2) : measurable_wrt (paired_index_functions_vector Y N' i) (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) := by
  intro a b hab
  have h0 : a (trace_JAJA Y 0) = b (trace_JAJA Y 0) := congrFun hab ⟨trace_JAJA Y 0, by simp [three_element_test_set]⟩
  have h1 : a (trace_JAJA N' 1) = b (trace_JAJA N' 1) := congrFun hab ⟨trace_JAJA N' 1, by simp [three_element_test_set]⟩
  have h2 : a (trace_JAJA N' 2) = b (trace_JAJA N' 2) := congrFun hab ⟨trace_JAJA N' 2, by simp [three_element_test_set]⟩
  fin_cases i <;> simp [paired_index_functions_vector, weighted_index_function_def, difference_index_function_def, inv_apply_2, probabilistic_independence_bounds.submodule_finite_support_basis, h0, h1, h2]

theorem main_existence_theorem_additive_combinatorics_sieve_5 (automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D) (hw : prime_interval_and_condition_prop) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {Y N' : ℕ} {δ ζ : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (y_le_p : Y ≤ p)
    (hQ : p ^ (n + 1) ≤ Y * N') (h_prime_contains : p ^ n ≤ N') (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S)
    (hnp : n * Real.log p ≤ S) (nonvanishing_log_representation : Real.sqrt (2 * Real.log ((Y : ℝ) * N')) + 1 ≤ S) (ht : 1 ≤ t) (height_pos_x : 0 < entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S) (h_bound_le_y : entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S ≤ Y)
    (p_minus_y_bound : (p : ℝ) - Y ≤ ζ * entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S) (hζ : ζ ≤ 1) (zeta_nonneg : 0 ≤ ζ)
    (sieve_size_bound : 4 * entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S + k ≤ p) (k_at_least_three : 3 ≤ k) (theorem_implies : k * t ≤ p)
    (hτ : entropy_and_multiconstraint_error_bounds.ratio_P_n_Nprime p n N' ≤ 1 / 8) (e_le_tau_pow : entropy_and_multiconstraint_error_bounds.global_relation_ennreal S p n Y N' ≤ 1) (h_nonneg_22 : entropy_and_multiconstraint_error_bounds.entropy_sqrt_bound S p n N' ≤ δ ^ 2 / 4)
    (sieve_error_bound_3 : δ ^ 2 / 4 + 2 * entropy_and_multiconstraint_error_bounds.final_sqrt_bound S p n Y N' + entropy_and_multiconstraint_error_bounds.scaled_double_inverse S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1)
    (h_delta_nonneg_3 : 0 < δ) :
    ∃ convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n), valid_modular_assignment (entropy_and_multiconstraint_error_bounds.ratio_P_n_Nprime p n N') ![convolution_arg_2, convolution_arg] (paired_index_functions_vector Y N') ∧
      ∀ᶠ I in atTop, ∀ [Fintype (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) I)],
        Nonempty (sieve_hypotheses_structure automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om (three_element_test_set Y N') (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) I)
          Y N' (entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S) (entropy_and_multiconstraint_error_bounds.scaled_double_inverse S k) (1 / k) δ S (entropy_and_multiconstraint_error_bounds.final_sqrt_bound S p n Y N') (δ ^ 2 / 4) ζ) := by
  have hp : p.Prime := Fact.out
  have hm : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  obtain ⟨E₁, E₂, hU, hi, h₁, h₂⟩ := approximation_error_bound_additive_combinatorics_sieve_3 (m := p ^ n) hY hN hm h_prime_contains
  have e₀ : 2 * ((p ^ n : ℕ) : ℝ) / N' = entropy_and_multiconstraint_error_bounds.ratio_P_n_Nprime p n N' := by simp [entropy_and_multiconstraint_error_bounds.ratio_P_n_Nprime]
  rw [e₀] at h₁ h₂
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have scaled_inv_nonneg : 0 ≤ entropy_and_multiconstraint_error_bounds.scaled_double_inverse S k := by unfold entropy_and_multiconstraint_error_bounds.scaled_double_inverse; positivity
  have exists_good_approximation : valid_modular_assignment (entropy_and_multiconstraint_error_bounds.ratio_P_n_Nprime p n N') ![E₁, E₂] (paired_index_functions_vector Y N') := by
    refine ⟨?_, ?_⟩
    · have e : (fun o (α : Fin 2) => (![E₁, E₂] : Fin 2 → saturation_set → ZMod (p ^ n)) α o) = fun o => ![E₁ o, E₂ o] := by
        funext o α
        fin_cases α <;> rfl
      rw [e]
      exact cone_shift_subtraction_properties.pair_preserves_support_condition hU
    · intro α
      fin_cases α
      · exact h₁
      · exact h₂
  refine ⟨E₁, E₂, exists_good_approximation, ?_⟩
  have not_indep_x : ∀ i, DependsOn (paired_index_functions_vector Y N' i) ((three_element_test_set Y N' : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun i =>
    independent_family_measure.depends_on_rename (independent_family_measure.depends_on_projection _) (pair_construction_property Y N' i)
  have h_kernel_cond : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_entropy_bound_6 := main_entropy_dependence_bound automorphic_data_structure_automorphic_equivariance_bounds not_indep_x exists_good_approximation hτ h_kernel_cond
  have hHN : diophantine_approximation_condition_additive_combinatorics_sieve automorphic_data_structure_automorphic_equivariance_bounds n (three_element_test_set Y N') ![E₁, E₂] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (h_entropy_bound_6 a c ha hc ha' hc' v).mono h_nonneg_22
  obtain ⟨norm_eq_self_2, scaled_bound_lower, -⟩ := norm_bound_sqrt_two_log_YN W hY hN
  have h_obtain_9 : p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N'))) + 1 ≤ S := by linarith
  have h_norm_bound_7 : ∀ v : ℤ, p_adic_norm_formula (gamma_condition W (combined_modular_function_with_weight Y N' v)) ≤ S := fun v => by
    have := scaled_bound_lower v
    linarith
  have h_measure_nonneg_2 : 0 ≤ entropy_and_multiconstraint_error_bounds.global_relation_ennreal S p n Y N' := by unfold entropy_and_multiconstraint_error_bounds.global_relation_ennreal entropy_and_multiconstraint_error_bounds.ratio_P_n_Nprime; positivity
  have edges : ∀ v : ℤ, |v| ≤ entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S → |v + p - Y| ≤ 2 * entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S →
      Nonempty (lifting_data_additive_combinatorics_sieve W n v E₁ E₂ (three_element_test_set Y N') (combined_modular_function_with_weight Y N' v) (combined_modular_function_with_weight Y N' (v + p))
        (entropy_and_multiconstraint_error_bounds.final_sqrt_bound S p n Y N')) := by
    intro v boolean_component_weight hv'
    obtain ⟨L⟩ := lifting_existence_additive_combinatorics_sieve (H' := entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S) hY hN y_le_p boolean_component_weight hv' hQ hU hi h₁ h₂
    exact lifting_data_structure_additive_combinatorics_sieve.main_existence_theorem_additive_combinatorics_sieve_4 hY hN y_le_p boolean_component_weight hv' h_bound_le_y hQ hU h_measure_nonneg_2 e_le_tau_pow L W
  have card_filter_bound : (finset_to_onepoint_image p (entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S) k).card = k := by
    classical
    unfold finset_to_onepoint_image
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact indexing_map_density_and_fiber_bounds.interval_residues_card_eq_k (by omega)
  have h_k_delta_bound : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := main_additive_combinatorics_sieve automorphic_data_structure_automorphic_equivariance_bounds hw h hU (N' := finset_to_onepoint_image p (entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S) k) (by omega) h_k_delta_bound hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((finset_to_onepoint_image p (entropy_and_multiconstraint_error_bounds.onepoint_image_finset_probabilistic_independence_bounds Y S) k).card : ℝ)⁻¹ + 1 / k) = entropy_and_multiconstraint_error_bounds.scaled_double_inverse S k := by
    rw [card_filter_bound]
    simp [entropy_and_multiconstraint_error_bounds.scaled_double_inverse, one_div]
  rw [eT] at T
  have h_delta_prime_bound : 1 / (k : ℝ) ≤ entropy_and_multiconstraint_error_bounds.scaled_double_inverse S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 transition_matrix_existence.le
    simp only [entropy_and_multiconstraint_error_bounds.scaled_double_inverse, one_div]
    nlinarith
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.proj_fixed_points (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) I)
        (preserves_truncation (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n) (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) E₁ E₂
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexed_module_construction W (three_element_test_set Y N')))
        (preserves_truncation (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (shifted_by_half_sequence_construction_and_weighted_identities_2 t lam e om n)
          (shifted_by_half_sequence_construction_and_weighted_identities_3 t lam e om n) E₁ E₂ (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexed_module_construction W (three_element_test_set Y N'))) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.projection_convergence (independent_family_measure.reindex_is_local _) _ (by positivity)
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      equiv_extension_preserves_injectivity := hU
      T := T
      h_delta_prime_bound := h_delta_prime_bound
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      h_norm_bound_17 := h_obtain_9
      h_norm_bound_7 := h_norm_bound_7
      ht := ht
      hH := hHN
      edges := edges
      y_le_p := y_le_p
      p_minus_y_bound := p_minus_y_bound
      hζ := hζ
      sieve_size_bound := sieve_size_bound
      k_at_least_three := k_at_least_three
      theorem_implies := theorem_implies
      hG := fun g hg => hg.1
      hpr := hI
      hη := by unfold entropy_and_multiconstraint_error_bounds.final_sqrt_bound; positivity
      h_nonneg_22 := by positivity
      sieve_error_bound_3 := sieve_error_bound_3
      hδ1 := hδ1
      h_delta_nonneg_3 := h_delta_nonneg_3.le
      delta_nonneg := h_k_delta_bound.le
      zeta_nonneg := zeta_nonneg
      height_pos_x := height_pos_x }

end additive_combinatorics_sieve
