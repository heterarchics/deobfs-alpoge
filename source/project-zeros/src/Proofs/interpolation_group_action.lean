module
public import Proofs.gluon_element_construction

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.interpolation_group_action

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_gluon_element (w : main_construction_data_additive_combinatorics_sieve L) {ν : Type} [Fintype ν] [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
    (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (hX : uniform_random_variable fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : 𝓞 L) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g (X x) = w.elementary_row_map 1 (X x) (fun o => u * w.twisted_module_map 1 (X y) o) ∧
      ∀ γ, γ ≠ x → loc_action g (X γ) = X γ := by
  let Z : product_finite_type → (∀ γ : {γ // γ ≠ x}, vec_mod_q w.D (reindexed_Q γ)) := fun o γ => X γ o
  have hsplit : uniform_random_variable (shifted_pair (X x) Z) := indep_equiv_map hX (Equiv.piSplitAt x fun γ => vec_mod_q w.D (reindexed_Q γ))
  obtain ⟨exponent_bound_2, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, vec_mod_q w.D (reindexed_Q γ)) → vec_mod_q w.D (reindexed_Q x) ≃ vec_mod_q w.D (reindexed_Q x) := fun z =>
    Equiv.addRight (basis_repr_to_zmod (w.basis_poly_term 1) (reindexed_Q x) (u * lift_vec_to_O (w.basis_poly_term 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := exists_adjusted_element exponent_bound_2 hind e
  refine ⟨g, by rw [hg1]; rfl, fun γ hγ => ?_⟩
  funext o
  exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩

theorem value_independence (w : main_construction_data_additive_combinatorics_sieve L) {ν : Type} [Fintype ν] [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)]
    (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (hX : uniform_random_variable fun o γ => X γ o) (x : ν) : uniform_random_variable (X x) :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_equiv_map hX (Equiv.piSplitAt x fun γ => vec_mod_q w.D (reindexed_Q γ)))).1

theorem group_action_invariant_interpolation_group_action {w : main_construction_data_additive_combinatorics_sieve L} (g : equiv_relabeling_as_monodromy_matrix) (y : w.W.M.F) : norm_from_origin (g • y) = norm_from_origin y := by
  have h := smul_preserves_distance g y y
  rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at h
  exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.interpolation_group_action
