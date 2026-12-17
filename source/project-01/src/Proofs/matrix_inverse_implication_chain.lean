import Proofs.equiv_polynomial_axioms
import Proofs.finite_support_sections

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.measurability_and_transfer clifford_algebra_representations

theorem stabilizer_lattice_factor.from_avg (K : full_closure_structure) (valuation_bound_polynomial_eval_matrix_transcendence : valuation_closure_property) (coeff_lift_surjective : equiv_main_axioms) (pl : equiv_linear_algebra_axioms) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {s N T p e : Γ.α → ℕ} {F : ∀ a, approximate_eigen_valuation (s a) (N a) ℂ}
    {y : ∀ a, Fin (T a) → ℂ} {w : ∀ a, Fin (p a) → ℂ} (hs : prime_ideal_with_homogeneous_conditions Γ s) (hN : prime_ideal_with_homogeneous_conditions Γ N) (hT : prime_ideal_with_homogeneous_conditions Γ T) (hp : prime_ideal_with_homogeneous_conditions Γ p) (he : prime_ideal_with_homogeneous_conditions Γ e)
    (hF : transcendence_period_bounds Γ F) (hy : vec_2 Γ y) (hw : vec_2 Γ w) : formula_in_context Γ fun a => ∃ g g' : Fin (N a) → Fin (N a) → ℂ,
      Matrix.of g * Matrix.of g' = 1 ∧ (∀ i j, polynomial_data_structure (e a) (y a) (g i j)) ∧
        ∀ α, (matrix_substitution_polynomial g (F a)).coeff α ∈ {t | polynomial_data_structure (e a) (w a) t} := by
  have t := filtered_measure K hN
  refine witt_index_inl K t t fun Δ σ μ g hg => witt_index_inl K (indexed_family_pullback_along_sigma K μ t :) (indexed_family_pullback_along_sigma K μ t :) fun Θ τ μ' g' hg' => ?_
  have M := morphism_composition_predicate_morphism_family_closure K μ μ'
  have a1 := divided_power_add_mul K (indexed_family_pullback_along_sigma K M t :) (g := fun b => Matrix.of (g (τ b))) (g' := fun b => Matrix.of (g' b)) (analytic_shift_preservation K μ' hg :) hg'
  have morphism_evaluation_at_points : poly_bound_inductive Δ fun b => {t | polynomial_data_structure (e (σ b)) (w (σ b)) t} := section_existence_from_universal K (Z := fun b => {t | polynomial_data_structure (e (σ b)) (w (σ b)) t})
    fun Ξ ρ μ'' c hc => ((valuation_bound_polynomial_eval_matrix_transcendence Ξ _ (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K μ μ'' :) (filtered_measure K hp) :) _ _ c (natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K μ μ'' :) he :) (analytic_shift_preservation K (morphism_composition_predicate_morphism_family_closure K μ μ'' :) hw :) hc).2.2 :)
  have a3 := ((coeff_lift_surjective.1 Δ _ (indexed_family_pullback_along_sigma K μ (fin_suffix K (filtered_measure K (nat_val_add K hs (const_nat_is_pred 1))) t) :)).2 _ _ _ morphism_evaluation_at_points
    (((pl Δ _ _ (natural_transform_pullback_morphism K μ hs :) (natural_transform_pullback_morphism K μ hN :)).2 _ (analytic_shift K μ hF :)).1 g hg).1 (natural_transform_pullback_morphism K μ he :)).1
  have a2 : formula_in_context Δ fun b => ∀ i j, polynomial_data_structure (e (σ b)) (y (σ b)) (g b i j) := by
    refine forall_measurable K (indexed_family_pullback_along_sigma K μ t :) fun Ξ ρ m i hi => forall_measurable K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K μ m :) t :) fun Ψ π m' j hj => ?_
    have M' := morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K μ m :) m'
    exact ((valuation_bound_polynomial_eval_matrix_transcendence Ψ _ (indexed_family_pullback_along_sigma K M' (filtered_measure K hT) :) _ _ _ (natural_transform_pullback_morphism K M' he :) (analytic_shift_preservation K M' hy :) (e2 K (morphism_composition_predicate_morphism_family_closure K m m' :) hg (value_function_pullback_along_sigma K m' hi :) hj :)).2.2 :)
  exact (and_of_pred K a1 (predicate_pullback_along_sigma K μ' (and_of_pred K a2 a3) :) :)

theorem main_implication_chain_main_implication_chain_5_3 : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_linear_algebra_axioms → pointwise_linear_combination :=
  fun f coeff_lift_surjective _ pl Γ _ _ hs hN _ _ _ _ _ hT hk hG hy _ _ _ hp hw =>
    (stabilizer_lattice_factor.from_avg f.tofull_closure_structure f.val_closure_prop coeff_lift_surjective pl hs hN hT hp hk ((pl Γ _ _ hs hN).1 _ hG) hy hw :)

end ideal_saturation_main_theorems.E
