import Proofs.gauge_data_framework
import Proofs.section_valuation
import Proofs.nonvanishing_substitution

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.C
open MvPolynomial arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer ideal_saturation_main_theorems.E
attribute [local irreducible] nonvanishing_with_ideal_membership prime_ideal_property linear_independence_condition_effective_nullstellensatz_framework existence_of_structured_data_effective_nullstellensatz_framework nonvanishing_wronskian_condition divisibility_condition_construction_data closure_under_ops_analytic_closure_operations extended_generator_family zero_adjoined_range transcendence_period_bounds bounded_degree_condition_witness_weighted_valuation formula_in_context flatness_data adic_completion_fundamentals homogeneous_injective_system

theorem opaque_main_implication_chain_effective_nullstellensatz_framework : structure_extended_data → prop_galois_descent → prop_frobenius_type → prop_taylor_approximation → universal_pointwise_predicate main_implication_effective_nullstellensatz_framework_2 := by
  intro o gt ce bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : full_closure_structure := o.toanalytic_data.tofull_closure_structure
  have y := filtered_measure K hN
  have s1 : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).s + 1 := nat_val_add K hs (const_nat_is_pred 1)
  have n1 : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).n + 1 := nat_val_add K hn (const_nat_is_pred 1)
  have hc : prime_ideal_with_homogeneous_conditions Γ fun z => (D z).N - ((D z).n + 1) := nat_val_sub K hN n1
  have transpose_J_fromRows_identity := filtered_measure K s1
  have zero_label := filtered_measure K hT
  have a1 := and_of_pred K (nat_val_le_is_prop K (const_nat_is_pred 1) ha) (nat_val_le_is_prop K n1 hN)
  have sz := (o.equiv_main_axioms_2.1 Γ _ zero_label).1 (fun z => (D z).y) hy
  have m := left_projection_relation K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b morphism_evaluation_at_points hb => (o.equiv_main_axioms_2.1 (Γ.index_reindexing_map fun z => Fin ((D z).s + 1)) _ (indexed_family_pullback_along_sigma K m y)).2 Z (fun z => (D z.1).G z.2) b morphism_evaluation_at_points hG hb
  have a2 := prop_val_forall_sigma_left K transpose_J_fromRows_identity (q (fun _ => Set.univ) (fun z => (D z.1).d) (compactness_and_coefficient_bounds.unit_family_is_valid K _) (natural_transform_pullback_morphism K m hd :)).2.2.1
  have a3 := prime_ideal_from_open_set.bounded_predicate_induction_step K hk (Φ := fun z e => nonvanishing_with_ideal_membership ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e coroot_commutes_with_other_e =>
    (o.equiv_resultant_prop Δ _ (indexed_family_pullback_along_sigma K c transpose_J_fromRows_identity) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (natural_transform_pullback_morphism K c hN :) (compactness_and_coefficient_bounds.section_map_morphism_pullback K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (natural_transform_pullback_morphism K c hc :) (natural_transform_pullback_morphism K c hd :) coroot_commutes_with_other_e).1
  have g := gt Γ _ transpose_J_fromRows_identity (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have a_le_t_minus_invR_times_J_with_Q := (g k hn hd ha hk).1
  have iterated_double_bound_ackermann_five := (g (fun z => (D z).e) hn hd ha he).2
  have iterate_ack_four_le_ack_six := prop_val_forall_sigma_left K transpose_J_fromRows_identity (q (fun z => zero_adjoined_range (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ zero_adjoined_range (D z).y}) sz :) (natural_transform_pullback_morphism K m he :)).2.1
  have sg := (o.h_equiv_ring_ops_closed.2 Γ _ transpose_J_fromRows_identity (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have tsum_power_series := sup_over_finset K transpose_J_fromRows_identity (fin_suffix K (morphism_to_option_family K transpose_J_fromRows_identity hc) (morphism_to_option_family K y hc))
  have a7 := forall_measurable K y (Φ := fun z l => divisibility_condition_construction_data (zero_adjoined_range (D z).y) (D z).e (extended_generator_family ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.h_equiv_ring_ops_closed.1 Δ _ (indexed_family_pullback_along_sigma K c y)
    have x := p.1 l hl
    exact o.equiv_main_axioms_2.2.1 Δ _ (indexed_family_pullback_along_sigma K c tsum_power_series) (fun b => (D (σ b)).N) (fun b => extended_generator_family ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (natural_transform_pullback_morphism K c hN :)
      (compactness_and_coefficient_bounds.section_map_morphism_pullback K c (G := fun z => extended_generator_family ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => zero_adjoined_range (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ zero_adjoined_range (D z).y}) sz :) (natural_transform_pullback_morphism K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (natural_transform_pullback_morphism K c he :))
  have iterated_ackermann_bound_galois_descent_iterated_bounds := bounded_nat_quantifier_transfer K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, existence_of_structured_data_effective_nullstellensatz_framework (E z) (k z) (D z).y τ ∧ nonvanishing_wronskian_condition (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => a2_2 K (filtered_measure K hp) (Φ := fun b τ => existence_of_structured_data_effective_nullstellensatz_framework (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      nonvanishing_wronskian_condition (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := morphism_composition_predicate_morphism_family_closure K c c'
      have v := analytic_shift_preservation K u (x := fun z => (D z).y) hy
      have p' := natural_transform_pullback_morphism K c' hp
      exact and_of_pred K (ce Θ _ (indexed_family_pullback_along_sigma K u zero_label) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (natural_transform_pullback_morphism K u hE :)
        (natural_transform_pullback_morphism K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (natural_transform_pullback_morphism K u hs :) (natural_transform_pullback_morphism K u hN :) (natural_transform_pullback_morphism K u hn :) (natural_transform_pullback_morphism K u hd :)
        (natural_transform_pullback_morphism K u ha :) (natural_transform_pullback_morphism K u hb :) (natural_transform_pullback_morphism K u he :) (natural_transform_pullback_morphism K u hT :) (natural_transform_pullback_morphism K u hk :) (compactness_and_coefficient_bounds.section_map_morphism_pullback K u (G := fun z => (D z).G) hG :) v
        (analytic_shift_preservation K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact pred_iff_subst (implies_of_pred K a1 (implies_of_pred K a2 (implies_of_pred K a3 (implies_of_pred K a_le_t_minus_invR_times_J_with_Q (implies_of_pred K iterated_double_bound_ackermann_five (implies_of_pred K (and_of_pred K iterate_ack_four_le_ack_six a7) iterated_ackermann_bound_galois_descent_iterated_bounds)))))) fun _ => Iff.rfl
end ideal_saturation_main_theorems.C
