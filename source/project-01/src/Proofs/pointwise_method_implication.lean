import Proofs.equiv_polynomial_axioms
import Proofs.nonvanishing_substitution

set_option autoImplicit false
namespace ideal_saturation_main_theorems.E
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer prime_ideal_from_open_set

theorem prime_ideal_from_open_set.bounded_counting_estimate (K : full_closure_structure) (mem : equiv_main_axioms) (map_aeval_2 : equiv_ring_operations_closed) (matrix_determinant_polynomial_ideal_saturation_main_theorems : equiv_linear_algebra_axioms) (can : equiv_divisibility_property) (subst_preserves_property : equiv_resultant_property) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} (D : Γ.α → enriched_data) {e : Γ.α → ℕ} (hs : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).s)
    (hN : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).N) (hn : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).n) (hd : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).d) (ha : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).a) (hb : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).b) (he : prime_ideal_with_homogeneous_conditions Γ e)
    (hG : approximation_transfer_3 Γ fun z => (D z).G) : formula_in_context Γ fun z => approximation_sequence (D z).n (D z).d (D z).a (D z).b (e z) (D z).G := by
  have J := filtered_measure K (Q_a_le_J K hs)
  have V := filtered_measure K hN
  have c := nat_val_sub K hN (Q_a_le_J K hn)
  have s := subst_preserves_property Γ _ J _ (fun z => (D z).G) hN hG _ _ _ c hd he
  have h1 := and_of_pred K (nat_val_le_is_prop K (const_nat_is_pred 1) hd) (nat_val_le_is_prop K (Q_a_le_J K hn) hN)
  have h2 := forall_measurable K J (Φ := fun z j => ((D z).G j).IsHomogeneous (D z).d) fun Θ τ m j hj =>
    ((mem.1 Θ _ (indexed_family_pullback_along_sigma K m V)).2 (fun _ => Set.univ) _ _ (trivial_membership_property K Θ) (section_map_morphism_pullback K (fun z => (D z).G) m hG hj) (natural_transform_pullback_morphism K m hd)).2.2.1
  have h3 := ((matrix_determinant_polynomial_ideal_saturation_main_theorems Γ _ _ hs hN).2 _ ((matrix_determinant_polynomial_ideal_saturation_main_theorems Γ _ _ hs hN).1 (fun z => (D z).G) hG)).2.2
  have sg := (map_aeval_2.2 Γ _ J _ (fun z => (D z).G) hN hG).2 _ c
  have h4 := forall_measurable K V (Φ := fun z l => divisibility_condition_construction_data Set.univ (e z) (extended_generator_family ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ e z)) fun Θ τ m l hl => by
    have x := (map_aeval_2.1 Θ _ (indexed_family_pullback_along_sigma K m V)).1 l hl
    exact mem.2.1 Θ _ (indexed_family_pullback_along_sigma K m (sup_over_finset K J (fin_suffix K (morphism_to_option_family K J c) (morphism_to_option_family K V c)))) _ (fun b => extended_generator_family ((D (τ b)).N - ((D (τ b)).n + 1)) (D (τ b)).G) (natural_transform_pullback_morphism K m hN)
      (nonvanishing_reindexed K (fun z => extended_generator_family ((D z).N - ((D z).n + 1)) (D z).G) m sg) (fun _ => Set.univ) _ _ (trivial_membership_property K Θ) (natural_transform_pullback_morphism K m he) (((map_aeval_2.1 Θ _ (indexed_family_pullback_along_sigma K m V)).2.2.1 _ _ x x).2.2.2.1 _ (natural_transform_pullback_morphism K m he))
  have h5 := can Γ _ J _ (fun z => (D z).G) hN hG _ _ _ _ hn ha hb he
  exact (and_of_pred K h1 (and_of_pred K h2 (and_of_pred K h3 (and_of_pred K s.1 (and_of_pred K s.2 (implies_of_pred K h4 h5))))) :)

theorem main_theorem_pointwise_method_implication : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_linear_algebra_axioms → equiv_divisibility_property → equiv_resultant_property → pointwise_method := by
  intro f mem map_aeval_2 matrix_determinant_polynomial_ideal_saturation_main_theorems can subst_preserves_property Γ D k hs hN hn hd ha hb _ _ hk hG _ _
  have K := f.tofull_closure_structure
  exact bounded_predicate_induction_step K hk (Φ := fun z e => approximation_sequence (D z).n (D z).d (D z).a (D z).b e (D z).G) fun Δ σ m e he => prime_ideal_from_open_set.bounded_counting_estimate K mem map_aeval_2 matrix_determinant_polynomial_ideal_saturation_main_theorems can subst_preserves_property (fun b => D (σ b)) (natural_transform_pullback_morphism K m hs :) (natural_transform_pullback_morphism K m hN :)
    (natural_transform_pullback_morphism K m hn :) (natural_transform_pullback_morphism K m hd :) (natural_transform_pullback_morphism K m ha :) (natural_transform_pullback_morphism K m hb :) he (nonvanishing_reindexed K (fun z => (D z).G) m hG)
end ideal_saturation_main_theorems.E
