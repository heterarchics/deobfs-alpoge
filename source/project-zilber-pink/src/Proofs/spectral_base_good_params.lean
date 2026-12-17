import Proofs.special_set_lift
import Proofs.flat_poly_structure
import Proofs.homogeneous_closure_proportional
import Proofs.lie_subalgebra_fiber_membership

set_option autoImplicit false
namespace diophantine_approximation_bounds_7.galois_gl_finite_fiber
open almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure
theorem homogenize_with_none (a : main_hypotheses_bundle_automorphic_transfer_framework_3) {g r M : ℕ} {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) (M0 : 0 < M)
    (h3 : 3 ∣ M) (go : ∃ c 𝒯, theta_series_lie_algebra.good_function_structure_probabilistic_independence_bounds g M c 𝒯) (monomial_to_poly : ∃ 𝒯, matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting (B.X r) (slice_by_index (theta_series_lie_algebra.co M) θ) 𝒯) 
    (al : ∀ (l : B.L r) x, compatible_tau_lie l x → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 (B.X r) (matrix_quadratic_form_bounds.F.theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) ∧
      matrix_quadratic_form_bounds.F.dim (B.X r) (matrix_quadratic_form_bounds.F.theta_specialization (slice_by_index (theta_series_lie_algebra.co M) θ)) (jet_universe_contains_special_set M (shifted_set l x)) = product_height l x) : lifting_condition_integrality_embedding_bounded B r M θ := by
  refine ⟨⟨M0, h3, go, _, b⟩, monomial_to_poly, fun x u z v => ?_, al⟩
  obtain ⟨c, 𝒮, go⟩ := go
  obtain ⟨_, monomial_to_poly⟩ := monomial_to_poly
  have graded_alg_hom_iterated := a.b.ps_val_galois g r M c 𝒮 go
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := automorphic_transfer_framework.M.proportional_components_decompose p (monomial_to_poly.ne _ v)
    obtain ⟨γ, c, e⟩ := graded_alg_hom_iterated.sep _ u.1 _ v.1 p1
    obtain ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    exact ⟨γ, c, δ, d, x, rfl, Prod.ext e e'⟩
  · rintro ⟨γ, c, δ, d, y, rfl, rfl⟩
    exact automorphic_transfer_framework.T.pairwise_product_proportional_integrality_embedding_bounded (((graded_alg_hom_iterated.mem γ).1 c).2 _ u.1) ((b.sep _ u.2 _ v.2).2 ⟨δ, d, rfl⟩)
theorem witt_trunc_lift {r : ℕ} : ∀ S ∈ (⊥ : theta_series_lie_algebra.Sub r), S.IsSymm := fun S u => by rw [show S = 0 from u]; exact Matrix.isSymm_zero
theorem good_params_for_seven_instance (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (f : diophantine_height_bound.symplectic_structure 7) : good_params_for_seven_diophantine_approximation_bounds_8 := fun g M l r B κ _ θ 𝒯 b =>
  have h3 := diophantine_height_bound.scaled_cardinality l
  (f.lb.simultaneous_vanishing_point g M l r ⊥ witt_trunc_lift).elim fun 𝒟 =>
    homogenize_with_none a b l.1 h3 (f.lb.good g M l) (f.weighted_matrix_sum g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (f.brumerkraemer_bound g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b)
theorem vanishing_iff_original (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (from_a : submodule_correspondence_property) (weighted_matrix_sum : rank_comparison_and_fiber_condition) (al : property_dimension_bound) : good_params_divisible_by_three_diophantine_approximation_bounds_8 := fun g =>
  theta_series_lie_algebra.chain_threshold_structure.mono (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (a.b.base_data_prop g) (a.b.sym_sub_nonempty g)) (theta_series_lie_algebra.chain_threshold_structure.tower_le_prod (weighted_matrix_sum g) (brumerkraemer_bound a from_a weighted_matrix_sum al g)))
    fun _ M0 ⟨⟨go, mu⟩, weighted_matrix_sum, al⟩ h3 r B κ _ θ 𝒯 b => (mu r ⊥ witt_trunc_lift).elim fun 𝒟 =>
      homogenize_with_none a b M0 h3 go (weighted_matrix_sum r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (al r ⊥ 𝒟 h3 B κ θ 𝒯 b)
end diophantine_approximation_bounds_7.galois_gl_finite_fiber
