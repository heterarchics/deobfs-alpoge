import Proofs.equiv_polynomial_axioms
import Proofs.finite_support_sections

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer
namespace clifford_algebra_representations

variable (K : full_closure_structure) (coeff_lift_surjective : equiv_main_axioms) (pf : equiv_ring_operations_closed) (pl : equiv_linear_algebra_axioms) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {s N c e : Γ.α → ℕ} {Z : Γ.α → Set ℂ}
  {F : ∀ a, approximate_eigen_valuation (s a) (N a) ℂ} {z : ∀ a, Fin (e a) → tree_node_tree_pullback_submodule (s a) (N a) → ℂ} {m : ∀ a, Fin (N a) × Fin (N a) → Fin (e a) → ℂ}
  (hs : prime_ideal_with_homogeneous_conditions Γ s) (hN : prime_ideal_with_homogeneous_conditions Γ N) (he : prime_ideal_with_homogeneous_conditions Γ e)
include K hs hN

theorem construction_exists : adic_completion_fundamentals Γ fun a => tree_node_tree_pullback_submodule (s a) (N a) := fin_suffix K (filtered_measure K (nat_val_add K hs (const_nat_is_pred 1))) (filtered_measure K hN)

include he

theorem one_2 (morphism_evaluation_at_points : poly_bound_inductive Γ Z) (hz : vec_2 Γ fun a (u : Fin (e a) × tree_node_tree_pullback_submodule (s a) (N a)) => z a u.1 u.2)
    (hm : vec_2 Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    formula_in_context Γ fun a => ∀ t, (∀ q, z a t q ∈ Z a) ∧ ∀ u, m a u t ∈ Z a := by
  refine forall_measurable K (filtered_measure K he) fun Δ σ μ t ht => and_of_pred K (forall_measurable K (indexed_family_pullback_along_sigma K μ (construction_exists K hs hN) :) fun Θ τ μ' q hq => ?_)
    (forall_measurable K (indexed_family_pullback_along_sigma K μ (fin_suffix K (filtered_measure K hN) (filtered_measure K hN)) :) fun Θ τ μ' u hu => ?_)
  · exact (substitution_preserves_property K (morphism_composition_predicate_morphism_family_closure K μ μ' :) morphism_evaluation_at_points (e2 K (morphism_composition_predicate_morphism_family_closure K μ μ' :) hz (value_function_pullback_along_sigma K μ' ht :) hq :) :)
  · exact (substitution_preserves_property K (morphism_composition_predicate_morphism_family_closure K μ μ' :) morphism_evaluation_at_points (e2 K (morphism_composition_predicate_morphism_family_closure K μ μ' :) hm hu (value_function_pullback_along_sigma K μ' ht :) :) :)

include pf pl

theorem computable_binary_composition_computable_function_closure_5 (hF : transcendence_period_bounds Γ F) (hz : vec_2 Γ fun a (u : Fin (e a) × tree_node_tree_pullback_submodule (s a) (N a)) => z a u.1 u.2)
    (hm : vec_2 Γ fun a (u : (Fin (N a) × Fin (N a)) × Fin (e a)) => m a u.1 u.2) :
    formula_in_context Γ fun a => ∀ (Y : Fin (N a) → Fin (N a) → ℂ) u, ∑ t, m a u t * eval (z a t) (matrix_differential_operator_ideal_saturation_main_theorems Y (F a)) = Y u.1 u.2 := by
  refine forall_phi_finite_support K (filtered_measure K hN) (filtered_measure K hN) fun Δ σ μ Y hY => forall_measurable K (indexed_family_pullback_along_sigma K μ (fin_suffix K (filtered_measure K hN) (filtered_measure K hN)) :) fun Θ τ μ' u hu => ?_
  have hA := (((pl Δ _ _ (natural_transform_pullback_morphism K μ hs :) (natural_transform_pullback_morphism K μ hN :)).2 _ (analytic_shift K μ hF :)).1 Y hY).2
  have M := morphism_composition_predicate_morphism_family_closure K μ μ'
  refine eq K (sc_from_ack K (indexed_family_pullback_along_sigma K M (filtered_measure K he) :) fun Ξ ρ μ'' t ht => ?_) (analytic_apply_shift K μ' hY hu :)
  have M' := morphism_composition_predicate_morphism_family_closure K M μ''
  have hA' := analytic_shift K (morphism_composition_predicate_morphism_family_closure K μ' μ'' :) hA
  exact (sigma_fst_U K (e2 K M' hm (value_function_pullback_along_sigma K μ'' hu :) ht :)
    (((pf.1 Ξ _ (indexed_family_pullback_along_sigma K M' (construction_exists K hs hN) :)).2.2.1 _ _ hA' hA').2.2.2.2 _ (row K M' hz ht :)) :)

include coeff_lift_surjective

theorem main_comparison (hc : prime_ideal_with_homogeneous_conditions Γ c) (morphism_evaluation_at_points : poly_bound_inductive Γ Z) (hF : transcendence_period_bounds Γ F) (hz : vec_2 Γ fun a (u : Fin (e a) × tree_node_tree_pullback_submodule (s a) (N a)) => z a u.1 u.2)
    {l : ∀ a, Fin (N a)} (hl : flatness_data Γ l) :
    formula_in_context Γ fun a => divisibility_condition_construction_data (Z a) (e a) (extended_generator_family (c a) fun t => build_triple (F a) (z a t)) (X (l a) ^ e a) := by
  have hG : approximation_transfer_3 Γ fun a t => build_triple (F a) (z a t) := conditional_select K (G := fun a t => build_triple (F a) (z a t)) fun Δ σ μ t ht =>
    (((pl Δ _ _ (natural_transform_pullback_morphism K μ hs :) (natural_transform_pullback_morphism K μ hN :)).2 _ (analytic_shift K μ hF :)).2.1 _ (row K μ hz ht :) :)
  have hX := (pf.1 Γ _ (filtered_measure K hN)).1 l hl
  exact (coeff_lift_surjective.2.1 Γ _ (sup_over_finset K (filtered_measure K he) (fin_suffix K (morphism_to_option_family K (filtered_measure K he) hc) (morphism_to_option_family K (filtered_measure K hN) hc))) N _ hN
    ((pf.2 Γ _ (filtered_measure K he) N _ hN hG).2 c hc) Z e _ morphism_evaluation_at_points he (((pf.1 Γ _ (filtered_measure K hN)).2.2.1 _ _ hX hX).2.2.2.1 e he) :)

theorem support_constraint (hc : prime_ideal_with_homogeneous_conditions Γ c) (morphism_evaluation_at_points : poly_bound_inductive Γ Z) (hF : transcendence_period_bounds Γ F) : formula_in_context Γ fun a => coefficient_set_matrix_factorization (Z a) (c a) (e a) (F a) := by
  unfold coefficient_set_matrix_factorization
  refine and_of_pred K ((coeff_lift_surjective.1 Γ _ (construction_exists K hs hN)).2 Z F e morphism_evaluation_at_points hF he).1 (witt_index_inl K (construction_exists K hs hN) (filtered_measure K he) fun Δ σ μ z hz =>
    witt_index_inl K (indexed_family_pullback_along_sigma K μ (filtered_measure K he) :) (indexed_family_pullback_along_sigma K μ (fin_suffix K (filtered_measure K hN) (filtered_measure K hN)) :) fun Θ τ μ' m hm => ?_)
  have M := morphism_composition_predicate_morphism_family_closure K μ μ'
  have hz' := analytic_shift_preservation K μ' hz
  have a1 := one_2 K (z := fun b => z (τ b)) (Z := fun b => Z (σ (τ b))) (natural_transform_pullback_morphism K M hs :) (natural_transform_pullback_morphism K M hN :) (natural_transform_pullback_morphism K M he :) (pS K M morphism_evaluation_at_points :) hz' hm
  have a2 := computable_binary_composition_computable_function_closure_5 K pf pl (z := fun b => z (τ b)) (natural_transform_pullback_morphism K M hs :) (natural_transform_pullback_morphism K M hN :) (natural_transform_pullback_morphism K M he :) (analytic_shift K M hF :) hz' hm
  refine and_of_pred K a1 (and_of_pred K a2 (forall_measurable K (indexed_family_pullback_along_sigma K M (filtered_measure K hN) :) fun Ξ ρ μ'' l hl => ?_))
  have M' := morphism_composition_predicate_morphism_family_closure K M μ''
  exact (main_comparison K coeff_lift_surjective pf pl (z := fun b => z (τ (ρ b))) (Z := fun b => Z (σ (τ (ρ b)))) (natural_transform_pullback_morphism K M' hs :) (natural_transform_pullback_morphism K M' hN :) (natural_transform_pullback_morphism K M' he :)
    (natural_transform_pullback_morphism K M' hc :) (pS K M' morphism_evaluation_at_points :) (analytic_shift K M' hF :) (analytic_shift_preservation K μ'' hz' :) hl :)

end clifford_algebra_representations

theorem main_composition_theorem_main_implication_chain_5_2 : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_linear_algebra_axioms → coefficient_matrix_factorization_property :=
  fun f coeff_lift_surjective pf pl Γ _ _ hs hN _ _ _ _ he hT hk hG hy _ =>
    (clifford_algebra_representations.support_constraint f.tofull_closure_structure coeff_lift_surjective pf pl hs hN he hk ((coeff_lift_surjective.1 Γ _ (filtered_measure f.tofull_closure_structure hT)).1 _ hy) ((pl Γ _ _ hs hN).1 _ hG) :)

end ideal_saturation_main_theorems.E
