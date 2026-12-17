module

public import Proofs.sieve_weighted_bounds
public import Proofs.quotient_seminorm_projection
public import Proofs.independent_family_props
public import Proofs.convex_finsum_properties

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.full_sieve_construction

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
  (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)

theorem local_pair_from_relation {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) : Loc fun o => ((fun k => X k o), fun b => full_theorem_hypotheses_bundle b o) := h.1

theorem local_from {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) : Loc fun o => fun k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o :=
  (R.local_pair_from_relation h).comp fun v k => add_basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (v.1 k) (-lift_vec_to_O (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (v.2 (R.index_to_component k)))

theorem local_pair_with_power_expression {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) :
    Loc fun o => ((fun b => basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (Q ^ R.r') (tendsto_to_zero_transverse_tendsto.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)), fun k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o) :=
  (R.local_pair_from_relation h).comp fun v => ((fun b => basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (Q ^ R.r') (lift_vec_to_O (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (v.2 b))),
    fun k => add_basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (v.1 k) (-lift_vec_to_O (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (v.2 (R.index_to_component k))))

theorem eq_zero_independence_sieve_construction_2 {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) : (R.wrapped_auxiliary_combination X full_theorem_hypotheses_bundle).step_mean = 0 :=
  is_nonpositive_on_special_set.step_mean (loc_implies_of_construction (R.local_from h))

theorem eq_zero_independence_sieve_construction_3 {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) : (R.zmod_two X full_theorem_hypotheses_bundle).step_mean = 0 :=
  is_nonpositive_on_special_set.step_mean (loc_implies_of_construction (R.local_pair_with_power_expression h))

end spectral_character_approximation.full_sieve_construction

namespace spectral_character_approximation.full_sieve_construction

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
  (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)

theorem finite_sum_preserves_property_independence_sieve_construction (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {ι : Type} (s : Finset ι) (y : ι → w.W.M.F)
    (hy : ∀ i ∈ s, is_nonpositive_on_special_set (y i)) : is_nonpositive_on_special_set (span_of_finset_pairwise s y) := by
  show is_nonpositive_on_special_set ((s.toList.map y).foldr (· ⊞₂ ·) 0)
  have key : ∀ l : List ι, (∀ i ∈ l, is_nonpositive_on_special_set (y i)) → is_nonpositive_on_special_set ((l.map y).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      have := w.is_dense_field_ext
      exact entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.zero_is_in_cone
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons]
      exact (Ext.norm_add_nonneg_smul w.tomasking_structure.toExt).2.1 _ _ (hl i List.mem_cons_self)
        (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

theorem X_k_satisfies_independence_sieve_construction {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    [NeZero tendsto_to_zero_transverse_tendsto.q] (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) (k : R.irreducible_complex_representation_data) : uniform_random_variable (X k) := by
  have h1 : uniform_random_variable (shifted_pair (fun o k => X k o) (fun o b => full_theorem_hypotheses_bundle b o)) := h
  exact (indep_pi_iff.1 (independent_family_measure.indep_fst h1)).1 k

theorem eq_zero_independence_sieve_construction_4 {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) (hT : ∀ k, chain_and_tails_property tendsto_to_zero_transverse_tendsto.w R.sc' R.nat_matrix_to_real R.B' tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)))
    (hA : is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q) : (R.construct_height_function X).step_mean = 0 := by
  have := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  apply is_nonpositive_on_special_set.step_mean
  exact finite_sum_preserves_property_independence_sieve_construction tendsto_to_zero_transverse_tendsto.w _ _ fun k _ => R.ℛ.apply_satisfies (X k) (hT k) hA (R.X_k_satisfies_independence_sieve_construction h k)

end spectral_character_approximation.full_sieve_construction

namespace spectral_character_approximation.full_sieve_construction

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}
  (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)

theorem b_satisfies {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    [NeZero tendsto_to_zero_transverse_tendsto.q] (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) (b : Fin tendsto_to_zero_transverse_tendsto.I) : uniform_random_variable (full_theorem_hypotheses_bundle b) := by
  have h1 : uniform_random_variable (shifted_pair (fun o k => X k o) (fun o b => full_theorem_hypotheses_bundle b o)) := h
  exact (indep_pi_iff.1 (independent_family_measure.pair_independent_snd h1)).1 b

theorem eq_zero_independence_sieve_construction_5 {X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q} {full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q'}
    (h : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle) (h1 : 1 ≤ tendsto_to_zero_transverse_tendsto.log_sq_ceiling) (h2 : tendsto_to_zero_transverse_tendsto.log_sq_ceiling ≤ R.sc'.n) (hA : is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.log_sq_ceiling R.q')
    (p : R.supp) (v : Fin tendsto_to_zero_transverse_tendsto.I → main_structure_spectral_character_approximation.weight_function_type L)
    (boolean_component_weight : ∀ b, (R.L' p).good_vector_condition_spectral_character_approximation tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.prime_scaled_bound p.1) (v b)) : (R.convolution_like_def p.1 p.2 v X full_theorem_hypotheses_bundle).step_mean = 0 := by
  have := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  apply is_nonpositive_on_special_set.step_mean
  refine (Ext.norm_add_nonneg_smul tendsto_to_zero_transverse_tendsto.w.tomasking_structure.toExt).2.1 _ _ ?_ ((loc_implies_of_construction (R.local_from h)).smul _)
  refine finite_sum_preserves_property_independence_sieve_construction tendsto_to_zero_transverse_tendsto.w _ _ fun b _ => ?_
  have hT : chain_and_tails_property tendsto_to_zero_transverse_tendsto.w R.sc' R.nat_matrix_to_real R.B' tendsto_to_zero_transverse_tendsto.log_sq_ceiling ((R.L' p).weighted_step_function (v b)) :=
    ⟨h1, h2, (R.L' p).g, (R.L' p).beta_T_bounds, (R.L' p).beta_times_t_le_b_2, (boolean_component_weight b).2.2.2.1⟩
  exact (R.ℛ.apply_satisfies (full_theorem_hypotheses_bundle b) hT hA (R.b_satisfies h b)).smul _

end spectral_character_approximation.full_sieve_construction
