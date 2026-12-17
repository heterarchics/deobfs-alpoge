import Proofs.inductive_fiber_predicates
import Proofs.triangulation_transfer

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace automorphic_transfer_framework.M
open MvPolynomial almost_complex_lattice_automorphic automorphic_transfer_framework.T automorphic_transfer_framework.L augmented_filter_structure
open Finsupp (degree mapDomain)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds triplet_structure)
open matrix_quadratic_form_bounds.F (ring_like_structure_on_relation homogeneous_poly_eval_set_irreducible_component_dimension_3 theta_specialization)
open theta_series_lie_algebra (Over over_subfield_iff_liftable over_X over_C eval_bind_eval pair_action_identity co)
open theta_series_lie_algebra.C (over_preserved_by_rename monomial_over_subfield monomial_to_poly eval_monomial_symmetric_algebra_coefficients min_gap_nnreal complement_level_set_sup)
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r}
theorem _root_.diophantine_height_bound.predicate_holds_for_all_naturals {infinite_place_coefficient_data : ℕ} (a : main_hypotheses_bundle_automorphic_transfer_framework_3) : diophantine_height_bound.property_existence_and_separation infinite_place_coefficient_data := fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(slice_by_index _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := proportional_components_decompose p (univariate_slice_nonzero (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (membership_in_transformed_set_iff a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    pairwise_product_proportional_integrality_embedding_bounded ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (multiplicative_action_instance δ) ((membership_in_transformed_set_iff a D.symm u).1 t).2)⟩)⟩⟩
theorem _root_.diophantine_height_bound.combined_triangulation_field_degree_condition {infinite_place_coefficient_data : ℕ} (lb : diophantine_height_bound.good_structure_bundle infinite_place_coefficient_data) (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) : diophantine_height_bound.rank_comparison_and_fiber_condition infinite_place_coefficient_data := fun g => good_triples_height.holds_for_all_matrices.mono (lb.good g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.exists_reduction_family_2 g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := theta_series_lie_algebra.C.exists_uniform_degree D
  have mm : ∀ {γ δ}, theta_series_lie_algebra.fixes_low_vectors γ → δ ∈ B.D.tag_of 3 → ∀ p ∈ B.X r, map_submodule_by_linear γ δ p ∈ B.X r := fun u v p h =>
    ⟨theta_series_lie_algebra.group_action_preserves_subset a.G a.l u h.1, good_tuple_structure_polynomial_representation_and_determinant_solvers.group_action_preserves_subset x.lv v h.2⟩
  have fwd : ∀ {γ δ}, theta_series_lie_algebra.fixes_low_vectors γ → δ ∈ B.D.tag_of 3 → ∀ f ∈ theta_specialization (augmented_filter_structure.slice_by_index D.θ θ), ∃ f' ∈ theta_specialization (augmented_filter_structure.slice_by_index D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (map_submodule_by_linear γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a graded_alg_hom_iterated D u
    obtain ⟨G, g1, g2⟩ := linear_combination_of_evaluations x b (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one x.lv (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (trivial_parameters hP (pairwise_product_proportional_integrality_embedding_bounded (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((eval_bind_eval _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, top_level_sigma_equals_base, mul_assoc]
    exact congrArg _ ((eval_rename_row_scaling (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(slice_by_index _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨epsilon_ratio_multiplicative (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => monomial_over_subfield K _) (over_X K)
      (fun p w => ⟨⟨complement_level_set_sup graded_alg_hom_iterated w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, nonvanishing_scaled_variable _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      hensel_lemma_style a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((membership_in_transformed_set_iff a D.symm ((tendsto_pow_zero_of_eps.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (theta_series_lie_algebra.units_inv a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (inverse_cancels a (theta_series_lie_algebra.units_inv a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (theta_series_lie_algebra.units_inv a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), inverse_cancels a u δ h.1]⟩⟩⟩
  · simp only [eval_monomial_symmetric_algebra_coefficients, one_mul]
    exact theta_series_lie_algebra.C.weighted_degree_preservation hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := tendsto_pow_zero_of_eps.1 h
    obtain ⟨u1, double_submodule_via_product⟩ := (membership_in_transformed_set_iff a D.symm (s w)).1 u
    exact h z ⟨u1.1, double_submodule_via_product ▸ (s w).2⟩ fun f y e => (theta_series_lie_algebra.relation_at_zero y (pairwise_product_proportional_integrality_embedding_bounded ((D.sep _ (s w).1 _ u1.1).2 (theta_series_lie_algebra.element_in_closure _ u1))
      ⟨1, one_ne_zero, by rw [double_submodule_via_product, one_smul]⟩)).2 (e p w)
  · have e1 : theta_series_lie_algebra.rank_in_subset K (augmented_filter_structure.slice_by_index D.θ θ p) = _ := dimension_of_sum_pair a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : theta_series_lie_algebra.rank_in_subset K (augmented_filter_structure.slice_by_index (co M) θ p) = _ := dimension_of_sum_pair a.k.hRK (complement_level_set_sup graded_alg_hom_iterated w.1) (b.model.ne _ w.2)
    obtain ⟨q_bracket_bound, pm_identity, -, four_arg_typed_product⟩ := ((a.b.transc_rank_props g r M c 𝒮 hg 𝔲 D).2.1 (pair_action_identity K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left q_bracket_bound _, Nat.add_le_add_left pm_identity _, fun s => congrArg _ (four_arg_typed_product fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact homogeneous_vanishing_transfer_polynomial_evaluation_and_transfer_bounds (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((membership_in_transformed_set_iff a D.symm w).2 ⟨u, rfl⟩)) rfl
      (univariate_slice_nonzero (complement_level_set_sup graded_alg_hom_iterated u.1) (b.model.ne _ w.2)) hP o
end automorphic_transfer_framework.M
end
