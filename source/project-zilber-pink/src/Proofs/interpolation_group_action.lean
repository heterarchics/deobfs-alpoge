module
public import Proofs.gluon_element_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.interpolation_group_action

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_gluon_element (w : main_construction_data_additive_combinatorics_sieve L) {ν : Type} [Fintype ν] [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (hX : proper_analytic_action_data fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (u : 𝓞 L) :
    ∃ g : equiv_relabeling_as_monodromy_matrix, loc_action g (X x) = w.elementary_row_map 1 (X x) (fun o => u * w.twisted_module_map 1 (X y) o) ∧
      ∀ γ, γ ≠ x → loc_action g (X γ) = X γ := by
  let Z : saturation_set → (∀ γ : {γ // γ ≠ x}, uniform_ball w.D (algebraic_closure_Q_in_C γ)) := fun o γ => X γ o
  have hsplit : proper_analytic_action_data (pair_height_add (X x) Z) := equiv_preserves_valid_config hX (Equiv.piSplitAt x fun γ => uniform_ball w.D (algebraic_closure_Q_in_C γ))
  obtain ⟨exponent_bound_2, -, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hsplit
  let e : (∀ γ : {γ // γ ≠ x}, uniform_ball w.D (algebraic_closure_Q_in_C γ)) → uniform_ball w.D (algebraic_closure_Q_in_C x) ≃ uniform_ball w.D (algebraic_closure_Q_in_C x) := fun z =>
    Equiv.addRight (basis_repr_to_zmod (w.ext_galois_basis 1) (algebraic_closure_Q_in_C x) (u * inv_apply_2 (w.ext_galois_basis 1) (z ⟨y, hxy.symm⟩)))
  obtain ⟨g, hg1, hg2⟩ := exists_adjusted_element exponent_bound_2 hind e
  refine ⟨g, by rw [hg1]; rfl, fun γ hγ => ?_⟩
  funext o
  exact congrFun (congrFun hg2 o) ⟨γ, hγ⟩

theorem value_independence (w : main_construction_data_additive_combinatorics_sieve L) {ν : Type} [Fintype ν] [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
    (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (hX : proper_analytic_action_data fun o γ => X γ o) (x : ν) : proper_analytic_action_data (X x) :=
  (indep_pair_iff_probabilistic_independence_bounds_3.1 (equiv_preserves_valid_config hX (Equiv.piSplitAt x fun γ => uniform_ball w.D (algebraic_closure_Q_in_C γ)))).1

theorem group_action_invariant_interpolation_group_action {w : main_construction_data_additive_combinatorics_sieve L} (g : equiv_relabeling_as_monodromy_matrix) (y : w.W.M.F) : p_adic_norm_formula (g • y) = p_adic_norm_formula y := by
  have h := smul_preserves_distance g y y
  rw [norm_sq_eq_sq_norm, norm_sq_eq_sq_norm] at h
  exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 h

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.interpolation_group_action
