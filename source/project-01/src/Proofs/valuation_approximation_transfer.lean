import Proofs.equiv_polynomial_axioms
import Proofs.nonvanishing_substitution

set_option autoImplicit false
namespace ideal_saturation_main_theorems.E
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence derivation_frame_existence.primcodable_structure.measurability_and_transfer prime_ideal_from_open_set

theorem den_thm.den (K : full_closure_structure) (val : primcodable_structure.valuation_closure_property) (fg_implies_finite_span : pointwise_witness_main_property) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} (D : Γ.α → enriched_data) {k : Γ.α → ℕ} {u : Γ.α → ℂ} (hs : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).s) (hN : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).N)
    (hn : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).n) (ha : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).a) (hb : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).b) (hT : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).T) (hk : prime_ideal_with_homogeneous_conditions Γ k) (hG : approximation_transfer_3 Γ fun z => (D z).G)
    (hy : vec_2 Γ fun z => (D z).y) (hu : bounded_degree_condition_witness_weighted_valuation Γ u) : formula_in_context Γ fun z => u z ≠ 0 ∧ primcodable_structure.Val (k z) (D z).y (u z) ∧
      (∃ e' ≤ k z, ∃ γ, gamma_degree_bound_with_ideal_conditions {t | primcodable_structure.Val (k z) (D z).y (u z * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧ exists_matrix_factorization_main_implication_chain_5 {t | primcodable_structure.Val (k z) (D z).y (u z * t)} (k z) (D z).G := by
  have J := filtered_measure K (Q_a_le_J K hs)
  have T := filtered_measure K hT
  have w := index_map_apply K Γ fun _ => Unit
  have morphism_evaluation_at_points : poly_bound_inductive Γ fun z => {t | primcodable_structure.Val (k z) (D z).y (u z * t)} :=
    (val _ _ (indexed_family_pullback_along_sigma K w T) (fun z => k z.1) (fun z => (D z.1).y) (fun z => u z.1 * z.2 ()) (natural_transform_pullback_morphism K w hk) (analytic_shift_preservation K w hy :) (sigma_fst_U K (prime_ideal K w hu) (eval_unit_family K Γ))).1
  obtain ⟨Z, e⟩ : ∃ Z : Γ.α → Set ℂ, ∀ z, {t | primcodable_structure.Val (k z) (D z).y (u z * t)} = Z z := ⟨_, fun _ => rfl⟩
  simp only [e] at morphism_evaluation_at_points ⊢
  have h1 := (val Γ _ T k (fun z => (D z).y) u hk hy hu).1
  have h2 := bounded_nat_quantifier_transfer K hk (Φ := fun z e' => ∃ γ, gamma_degree_bound_with_ideal_conditions (Z z) (D z).n (D z).a (D z).b (k z) e' (D z).G γ) fun Δ σ m e' he =>
    fg_implies_finite_span Δ _ (indexed_family_pullback_along_sigma K m J) _ (fun b => (D (σ b)).G) (natural_transform_pullback_morphism K m hN) (nonvanishing_reindexed K (fun z => (D z).G) m hG) (fun b => Z (σ b)) _ _ _ _ _ (pS K m morphism_evaluation_at_points :) (natural_transform_pullback_morphism K m hn) (natural_transform_pullback_morphism K m ha) (natural_transform_pullback_morphism K m hb) (natural_transform_pullback_morphism K m hk) he
  have h3 := matrix_factorization_consequence K J hN (fun z => (D z).G) hG (fun z t => spanning_communicator_condition (Z z) (k z) t) fun Δ σ m t ht => product_powers K (Z := fun b => Z (σ b)) (pS K m morphism_evaluation_at_points :) (natural_transform_pullback_morphism K m hk) ht
  exact (and_of_pred K (term_nat_zero K hu) (and_of_pred K h1 (and_of_pred K h2 h3)) :)

theorem main_theorem_implication_chain_main_implication_chain_5 : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → pointwise_method → pointwise_witness_main_property → universal_pointwise_predicate dependent_solution_bound := by
  intro f mem _ holds_commutation_under_algebra_map fg_implies_finite_span Γ D k hs hN hn hd ha hb he hT hk hG hy hg E _
  have K := f.tofull_closure_structure
  have h1 := holds_commutation_under_algebra_map Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have en := (mem.1 Γ _ (filtered_measure K hT)).1 (fun z => (D z).y) hy
  have h2 := forall_measurable K (filtered_measure K (Q_a_le_J K hs)) (Φ := fun z j => closure_under_ops_analytic_closure_operations (zero_adjoined_range (D z).y) (D z).d ((D z).G j)) fun Θ τ m j hj =>
    ((mem.1 Θ _ (indexed_family_pullback_along_sigma K m (filtered_measure K hN))).2 (fun b => zero_adjoined_range (D (τ b)).y) _ _ (pS K m en :) (section_map_morphism_pullback K (fun z => (D z).G) m hG hj) (natural_transform_pullback_morphism K m hd)).2.1
  have h3 := witt_index_inr_inr_inr_inl K (Φ := fun z u => u ≠ 0 ∧ primcodable_structure.Val (k z) (D z).y u ∧ (∃ e' ≤ k z, ∃ γ, gamma_degree_bound_with_ideal_conditions {t | primcodable_structure.Val (k z) (D z).y (u * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧
    exists_matrix_factorization_main_implication_chain_5 {t | primcodable_structure.Val (k z) (D z).y (u * t)} (k z) (D z).G) fun Δ σ m u hu => den_thm.den K f.val_closure_prop fg_implies_finite_span (fun b => D (σ b)) (natural_transform_pullback_morphism K m hs :) (natural_transform_pullback_morphism K m hN :) (natural_transform_pullback_morphism K m hn :) (natural_transform_pullback_morphism K m ha :) (natural_transform_pullback_morphism K m hb :)
      (natural_transform_pullback_morphism K m hT :) (natural_transform_pullback_morphism K m hk) (nonvanishing_reindexed K (fun z => (D z).G) m hG) (analytic_shift_preservation K m hy :) hu
  exact (implies_of_pred K h1 (implies_of_pred K h2 h3) :)
end ideal_saturation_main_theorems.E
