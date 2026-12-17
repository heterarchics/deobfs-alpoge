module

public import Proofs.sieve_weighted_bounds
public import Proofs.galois_field_decomposition
public import Proofs.galois_approximation_norm
public import Proofs.joint_measure_shifts
public import Proofs.continuous_lub_selection
public import Proofs.bilinear_form_lipschitz_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.bilinear_form_lower_bound

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem lower_bound_for_field_element (hH : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ v : R.supp → Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L, (∀ p b, (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (v p b)) →
    ∀ (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'), R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle →
      ∀ p ∈ R.special_primes_attached, tendsto_to_zero_transverse_tendsto.scaled_x_squared * R.complexity_bound_independence_sieve_construction - tendsto_to_zero_transverse_tendsto.scaled_x_squared * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
        (R.dense_embedding p.1).b (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).base_point (R.scaled_auxiliary_measure X full_theorem_hypotheses_bundle)) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ⟨1, fun tendsto_to_zero_transverse_tendsto R hx v _ X full_theorem_hypotheses_bundle hU p _ => ?_⟩⟩
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have h_z_nonneg : (0 : ℝ) < R.Z := by linarith [R.lower_bound_z]
  have hh : 0 < tendsto_to_zero_transverse_tendsto.h := lt_of_lt_of_le (by positivity) R.sieve_height_bound
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have ht : 0 ≤ tendsto_to_zero_transverse_tendsto.scaled_x_squared := by unfold sieve_data_spectral_character_approximation.scaled_x_squared sieve_data_spectral_character_approximation.a₀; positivity
  let e : (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) × (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') ≃
      (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) × (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) tendsto_to_zero_transverse_tendsto.q (-lift_vec_to_O (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (z.2 (R.index_to_component k))), z.2)
      invFun := fun z => (fun k => z.1 k - basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) tendsto_to_zero_transverse_tendsto.q (-lift_vec_to_O (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (z.2 (R.index_to_component k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have hU' : uniform_random_variable fun o => ((fun k => X k o), fun b => full_theorem_hypotheses_bundle b o) := hU
  have h_analytic_at_5 : uniform_random_variable (shifted_pair (fun o k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o) (fun o b => full_theorem_hypotheses_bundle b o)) := indep_equiv_map hU' e
  have h_val_bound_6 : uniform_random_variable (fun o k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o) := indep_fst h_analytic_at_5
  have hL2 : Loc (fun o => ((fun b => basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (Q ^ R.r') (tendsto_to_zero_transverse_tendsto.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)),
      fun k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o)) := by
    obtain ⟨I, hI⟩ := hU'.1
    refine ⟨I, fun ω ω' hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hI hω)
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have h_witness_59 : ∀ b, full_theorem_hypotheses_bundle b ω = full_theorem_hypotheses_bundle b ω' := fun b => congrFun h2 b
    simp only [full_sieve_construction.auxiliary_linear_combination_independence_sieve_construction, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.elementary_row_map, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, hX, h_witness_59]
  have h_step_mean_zero_19 : (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle).step_mean = 0 := (loc_implies_of_construction h_val_bound_6.1).step_mean
  have h_step_mean_zero_7 : (tendsto_to_zero_transverse_tendsto.scaled_x_squared.toNNReal • R.zmod_two X full_theorem_hypotheses_bundle).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]
    unfold full_sieve_construction.zmod_two
    rw [(loc_implies_of_construction hL2).step_mean, mul_zero]
  have hb := ((R.dense_embedding p.1).pair_equiv_fin_mul.inner_product_and_distance_inequality (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (tendsto_to_zero_transverse_tendsto.scaled_x_squared.toNNReal • R.zmod_two X full_theorem_hypotheses_bundle)).1
  have hip : inner_product_form (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) (R.zmod_two X full_theorem_hypotheses_bundle) = R.complexity_bound_independence_sieve_construction := by
    rw [inner_symm_normed_cone_structure]
    unfold full_sieve_construction.zmod_two full_sieve_construction.wrapped_auxiliary_combination
    rw [inner_W_eq_H hL2 (indep_right (fun o b => basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (Q ^ R.r') (tendsto_to_zero_transverse_tendsto.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o))
      (fun o k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o)), entropy_eq_log_card_uniform h_val_bound_6]
    unfold full_sieve_construction.complexity_bound_independence_sieve_construction
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  rw [additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_19, additive_combinatorics_sieve.zero_component_implies_identity_additive_combinatorics_sieve h_step_mean_zero_7, inner_smul_right_normed_cone_structure, hip, Real.coe_toNNReal _ ht] at hb
  have h_x_le_pow8 : 0 ≤ tendsto_to_zero_transverse_tendsto.scaled_x_squared * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) := mul_nonneg ht (Real.rpow_nonneg hx0.le _)
  show tendsto_to_zero_transverse_tendsto.scaled_x_squared * R.complexity_bound_independence_sieve_construction - tendsto_to_zero_transverse_tendsto.scaled_x_squared * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) ≤
    (R.dense_embedding p.1).pair_equiv_fin_mul.b (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle) ((R.dense_embedding p.1).pair_equiv_fin_mul.base_point (tendsto_to_zero_transverse_tendsto.scaled_x_squared.toNNReal • R.zmod_two X full_theorem_hypotheses_bundle))
  linarith

end spectral_character_approximation.bilinear_form_lower_bound
