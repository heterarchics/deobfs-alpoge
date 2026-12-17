module
public import Proofs.cell_distance_bound
public import Proofs.product_metric_decomp
public import Proofs.shear_matrix_equidistribution
public import Proofs.box_lift_integral_sums
public import Proofs.action_distance_zmod_shift
public import Proofs.finset_sum_pair_ops
public import Proofs.admissible_density_projection
public import Proofs.conditional_expectation
public import Proofs.step_function_integration
public import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem sqrt_card_bound_on_sum {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : ℕ} [NeZero Q]
    [NeZero q] {a : ℕ → ℝ → ℝ≥0} (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T / 2)
    (J : σ → w.field_sieve_data sc Q a) (ζ : structure_with_cell_distance_bound w sc q a) {B : product_finite_type → σ → ZMod Q} {Z : product_finite_type → σ → ZMod q}
    (h_omega_bound_2 : uniform_random_variable fun o => (B o, Z o)) :
    inner_product_form (w.multi_sieve_apply (q := fun _ => Q) (a := fun _ => a) J (fun α o => B o α + ((Z o α).val : ZMod Q)))
                        (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤
      Real.sqrt (Fintype.card σ) / sc.T * norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) := by
  classical
  set F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B with hF
  have hpi : uniform_random_variable (fun o α => (B o α, Z o α)) := by
    exact matrix_word_data.composition_preserves_property_predicate_height_bounds
      (matrix_word_data.equiv_is_valid (Equiv.arrowProdEquivProdArrow σ (fun _ => ZMod Q) (fun _ => ZMod q)).symm) _ h_omega_bound_2
  obtain ⟨h_product_bound_7, hind⟩ := (indep_pi_iff (E := fun α o => (B o α, Z o α))).1 hpi
  obtain ⟨hB, one_point_weighted_sum_probabilistic_independence_bounds, h_indep_pair_12⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_omega_bound_2
  obtain ⟨h_indep_pi_2, h_pi_indep⟩ := (indep_pi_iff (E := fun α o => B o α)).1 hB
  have hX : uniform_random_variable fun o => zmod_shift_add (B o) (Z o) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds global_zeta_properties.box_pair_to_product_map _ h_omega_bound_2
  obtain ⟨indep_pi_family_2, -⟩ := (indep_pi_iff (E := fun α o => zmod_shift_add (B o) (Z o) α)).1 hX
  set a : σ → w.A.M.F := fun α => (J α).Y (fun o => B o α + ((Z o α).val : ZMod Q)) with ha
  set b : σ → w.A.M.F := fun α => ζ.Y (fun o => Z o α) with hb
  set f : σ → w.A.M.F := fun α => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => B o α) with hf
  have bilinear_form_add_left_pointwise_product_bilinear_shift : ∀ α, stabilizer_of_coloring (fun o => (B o α, Z o α)) (a α) ∧ (a α).step_mean = 0 := fun α =>
    ⟨((J α).fix _ (indep_pi_family_2 α)).mono (independent_family_measure.loc_composed_measurable (fun o => (B o α, Z o α)) fun p => p.1 + (p.2.val : ZMod Q)),
      (J α).mean _ (indep_pi_family_2 α)⟩
  have hfb : ∀ α, stabilizer_of_coloring (fun o => (B o α, Z o α)) (b α) ∧ (b α).step_mean = 0 := fun α =>
    ⟨(ζ.fix _ (independent_family_measure.pair_independent_snd (h_product_bound_7 α))).mono (independent_family_measure.loc_composed_measurable (fun o => (B o α, Z o α)) Prod.snd),
      ζ.mean _ (independent_family_measure.pair_independent_snd (h_product_bound_7 α))⟩
  have hff : ∀ α, stabilizer_of_coloring (fun o => (B o α, Z o α)) (f α) ∧ (f α).step_mean = 0 := fun α =>
    ⟨(W_Z_satisfies_predicate (h_indep_pi_2 α).1).mono (independent_family_measure.loc_composed_measurable (fun o => (B o α, Z o α)) Prod.fst),
      matrix_word_data.tow_mean_of_local_zero _ (h_indep_pi_2 α).1⟩
  have hFf : span_of_finset_pairwise Finset.univ f = F := additive_combinatorics_sieve.product_of_local_spaces w.A h_pi_indep fun α => (h_indep_pi_2 α).1
  have h1 : (2 * (1 / 2 : ℝ≥0)) = 1 := by norm_num
  have hL := additive_combinatorics_sieve.product_metric_double_perturbation w.A hind a f bilinear_form_add_left_pointwise_product_bilinear_shift hff (1 / 2)
  have hR := additive_combinatorics_sieve.product_metric_double_perturbation w.A hind b f hfb hff (1 / 2)
  rw [h1, one_smul, hFf] at hL hR
  simp only [one_smul] at hL hR
  have hcell : ∀ α, dist (a α ⊞₂ f α) (b α ⊞₂ f α) ≤ 1 / sc.T := by
    intro α
    have h := ζ.cell Q hq hQ (J α) (fun o => B o α) (fun o => Z o α) (h_product_bound_7 α)
    have he : shift_label (fun o => B o α) (lift_vec_to_O fun o => Z o α) = fun o => B o α + ((Z o α).val : ZMod Q) := by
      funext o
      simp [shift_label, lift_vec_to_O]
    rw [he] at h
    exact h
  have hfix : ∀ k, stabilizer_of_coloring (fun o => (B o k, Z o k)) (a k ⊞₂ f k) ∧ (a k ⊞₂ f k).step_mean = 0 := fun k =>
    ⟨sieve_projection_bounds.indep_add_mem (bilinear_form_add_left_pointwise_product_bilinear_shift k).1 (hff k).1, by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (bilinear_form_add_left_pointwise_product_bilinear_shift k).2, (hff k).2, add_zero]⟩
  have numerator_block_neg : ∀ k, stabilizer_of_coloring (fun o => (B o k, Z o k)) (b k ⊞₂ f k) ∧ (b k ⊞₂ f k).step_mean = 0 := fun k =>
    ⟨sieve_projection_bounds.indep_add_mem (hfb k).1 (hff k).1, by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, (hfb k).2, (hff k).2, add_zero]⟩
  have modular_difference_expression_derivative := additive_combinatorics_sieve.product_distance_squared w.A hind _ _ hfix numerator_block_neg
  have hT : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have tower_degree_lower_bound : dist (span_of_finset_pairwise Finset.univ fun k => a k ⊞₂ f k) (span_of_finset_pairwise Finset.univ fun k => b k ⊞₂ f k) ≤
      Real.sqrt (Fintype.card σ) / sc.T := by
    have hs : dist (span_of_finset_pairwise Finset.univ fun k => a k ⊞₂ f k) (span_of_finset_pairwise Finset.univ fun k => b k ⊞₂ f k) ^ 2 ≤
        (Real.sqrt (Fintype.card σ) / sc.T) ^ 2 := by
      rw [modular_difference_expression_derivative, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ k, dist (a k ⊞₂ f k) (b k ⊞₂ f k) ^ 2 ≤ ∑ _k : σ, (1 / sc.T) ^ 2 :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ dist_nonneg (hcell k) 2
        _ = (Fintype.card σ : ℝ) / sc.T ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow, one_pow]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hs
  have hpz : stabilizer_of_coloring Z (span_of_finset_pairwise Finset.univ b) ∧ (span_of_finset_pairwise Finset.univ b).step_mean = 0 :=
    ⟨(approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => ζ.toapproximation_data_field_sieve_construction).fix Z one_point_weighted_sum_probabilistic_independence_bounds, (approximation_data_field_sieve_construction.iInf_mem_x fun _ : σ => ζ.toapproximation_data_field_sieve_construction).mean Z one_point_weighted_sum_probabilistic_independence_bounds⟩
  have eval_ne_zero_3 : inner_product_form (span_of_finset_pairwise Finset.univ b) F = 0 := by
    have h := modular_pair_constructions.indep_add_left_cancels h_indep_pair_12.symm (zero_norm_implies_special_property hpz.2) hpz.1 ((fixed_set_of_cocycle_nonempty_closed B).1.zero) (W_Z_satisfies_predicate hB.1)
    rwa [op_zero_right, zero_cone_shift_subtraction_properties] at h
  have e1 := inner_product_identities.inner_op_smul F (span_of_finset_pairwise Finset.univ a) 1
  have e2 := inner_product_identities.inner_op_smul F (span_of_finset_pairwise Finset.univ b) 1
  rw [one_smul, hL] at e1
  rw [one_smul, hR] at e2
  have hq4 := inner_mixed_difference_bound (span_of_finset_pairwise Finset.univ fun k => a k ⊞₂ f k) (span_of_finset_pairwise Finset.univ fun k => b k ⊞₂ f k) F 0
  rw [inner_zero_right_normed_cone_structure_3, inner_zero_right_normed_cone_structure_3] at hq4
  have hn : dist F 0 = norm_from_origin F := rfl
  rw [hn] at hq4
  have log_lead_exists : 0 ≤ norm_from_origin F := dist_nonneg
  change inner_product_form (span_of_finset_pairwise Finset.univ a) F ≤ _
  rw [inner_symm_normed_cone_structure] at eval_ne_zero_3
  rw [inner_symm_normed_cone_structure (span_of_finset_pairwise Finset.univ fun k => a k ⊞₂ f k) F,
    inner_symm_normed_cone_structure (span_of_finset_pairwise Finset.univ fun k => b k ⊞₂ f k) F] at hq4
  have hm := mul_le_mul_of_nonneg_right tower_degree_lower_bound log_lead_exists
  rw [inner_symm_normed_cone_structure]
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates
