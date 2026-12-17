import Proofs.equiv_polynomial_axioms
import Proofs.section_valuation

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer
attribute [local irreducible] divisibility_condition_construction_data det_update_col_def valuation_ring_structure transcendence_period_bounds bounded_degree_condition_witness_weighted_valuation formula_in_context flatness_data adic_completion_fundamentals homogeneous_injective_system

theorem compactness_and_coefficient_bounds.homogeneous_polynomial_criterion (K : full_closure_structure) (coeff_lift_surjective : equiv_main_axioms) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {J : Γ.α → Type} [∀ a, has_injective_code (J a)] [∀ a, Fintype (J a)] (t : adic_completion_fundamentals Γ J) {N b : Γ.α → ℕ} (hN : prime_ideal_with_homogeneous_conditions Γ N) (hb : prime_ideal_with_homogeneous_conditions Γ b)
    (Φ : ∀ a, (J a → exponential_map_posdef (N a) ℂ) → Prop) (h : ∀ Δ σ (q : ∀ z, J (σ z) → exponential_map_posdef (N (σ z)) ℂ), homogeneous_injective_system Γ Δ σ → approximation_transfer_3 Δ q → formula_in_context Δ fun z => Φ (σ z) (q z)) :
    formula_in_context Γ fun a => ∀ g : J a → exponential_map_posdef (N a) ℂ, (∀ l, (g l).IsHomogeneous (b a)) → Φ a g := by
  have s := coeff_lift_surjective.2.2 Γ J t N b (fun a q => (∀ l, (q l).IsHomogeneous (b a)) ∧ ¬ Φ a q) hN hb fun Δ σ q m hq =>
    and_of_pred K (forall_measurable K (indexed_family_pullback_along_sigma K m t) (Φ := fun z l => (q z l).IsHomogeneous (b (σ z))) fun Θ τ m' l hl =>
      ((coeff_lift_surjective.1 Θ (fun z => Fin (N (σ (τ z)))) (filtered_measure K (natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K m m') hN) :)).2 (fun _ => Set.univ) (fun z => q (τ z) (l z)) (fun z => b (σ (τ z))) (compactness_and_coefficient_bounds.unit_family_is_valid K Θ)
        (compactness_and_coefficient_bounds.project_to_tail K m' (G := q) hq hl :) (natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K m m') hb :)).2.2.1) (analytic_not K (h Δ σ q m hq))
  exact pred_iff_subst (analytic_not K s) fun a => ⟨fun H ⟨q, _, u, v⟩ => v (H q u), fun H g u => by_contra fun v => H ⟨g, fun l => (u l).totalDegree_le, u, v⟩⟩

section
variable (K : full_closure_structure) (coeff_lift_surjective : equiv_main_axioms) (pf : equiv_ring_operations_closed) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {J : Γ.α → Type} [∀ a, has_injective_code (J a)] [∀ a, Fintype (J a)] (t : adic_completion_fundamentals Γ J) {N c d e : Γ.α → ℕ}
  {G : ∀ a, J a → exponential_map_posdef (N a) ℂ} (hN : prime_ideal_with_homogeneous_conditions Γ N) (hG : approximation_transfer_3 Γ G)
include K t hN hG
include coeff_lift_surjective in
theorem compactness_and_coefficient_bounds.polynomial_divisibility_result {J' : Γ.α → Type} [∀ a, has_injective_code (J' a)] [∀ a, Fintype (J' a)] (t' : adic_completion_fundamentals Γ J') (H : ∀ a, J' a → exponential_map_posdef (N a) ℂ) (hH : approximation_transfer_3 Γ H) (he : prime_ideal_with_homogeneous_conditions Γ e) :
    formula_in_context Γ fun a => ∀ j, divisibility_condition_construction_data Set.univ (e a) (H a) (G a j) := by
  have m := left_projection_relation K Γ J
  have a1 := coeff_lift_surjective.2.1 (Γ.index_reindexing_map J) (fun z => J' z.1) (indexed_family_pullback_along_sigma K m t') (fun z => N z.1) (fun z => H z.1) (natural_transform_pullback_morphism K m hN) (compactness_and_coefficient_bounds.section_map_morphism_pullback K m (G := H) hH :) (fun _ => Set.univ) (fun z => e z.1)
    (fun z => G z.1 z.2) (compactness_and_coefficient_bounds.unit_family_is_valid K _) (natural_transform_pullback_morphism K m he) hG
  exact (prop_val_forall_sigma_left K t a1 :)
include coeff_lift_surjective pf in
theorem compactness_and_coefficient_bounds.step_construction (hc : prime_ideal_with_homogeneous_conditions Γ c) (hd : prime_ideal_with_homogeneous_conditions Γ d) (he : prime_ideal_with_homogeneous_conditions Γ e) {x : ∀ a, Fin (N a) → ℂ} {ι : ∀ a, Fin (c a) → J a} {κ : ∀ a, Fin (c a) → Fin (N a)} (hx : vec_2 Γ x) (hι : flatness_data Γ ι)
    (hκ : flatness_data Γ κ) : formula_in_context Γ fun a => eval (x a) (det_update_col_def (G a) (ι a) (κ a)) ≠ 0 ∧ ∀ j, divisibility_condition_construction_data Set.univ (e a + d a)
      (Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) (G a j) := by
  have y := filtered_measure K hN
  have d1 := compactness_and_coefficient_bounds.section_inr_sum_embedding K (J := J) (vec_val_pair K hι hκ)
  have p1 := compactness_and_coefficient_bounds.section_map_base K (G := fun a => extended_generator_family (c a) (G a)) ((pf.2 Γ J t N G hN hG).2 c hc) d1
  have p2 := term_nat_zero K (approx_eq_base_case K (x := x) y p1 hx)
  have s1 : approximation_transfer_3 Γ fun a => G a ∘ ι a := (compactness_and_coefficient_bounds.if_then_pick K (G := G) hG hι :)
  have s2 : approximation_transfer_3 Γ fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : exponential_map_posdef (N a) ℂ) := (compactness_and_coefficient_bounds.shift_by_neg_mean K (x := x) he hx :)
  have a1 := (pf.1 Γ (fun a => Fin (N a)) y).2.2.2.2 (fun a => Fin (c a)) (fun a => G a ∘ ι a) (filtered_measure K hc) s1
  have a2 := a1.2.2.2 (fun a => Fin (e a) → Fin (N a)) (fun a (w : Fin (e a) → Fin (N a)) => (∏ i, (X (w i) - C (x a (w i))) : exponential_map_posdef (N a) ℂ)) s2
  have y2 := sup_over_finset K (filtered_measure K hc) (morphism_to_option_family K y he)
  have a3 := compactness_and_coefficient_bounds.polynomial_divisibility_result K coeff_lift_surjective t hN hG y2 (fun a => Sum.elim (G a ∘ ι a) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x a (w i)))) a2 (nat_val_add K he hd)
  exact pred_iff_subst (and_of_pred K p2 a3) fun a => and_congr (by rw [extended_generator_family, Sum.elim_inr]) Iff.rfl
include coeff_lift_surjective pf in
theorem compactness_and_coefficient_bounds.subst_preserves_property (hc : prime_ideal_with_homogeneous_conditions Γ c) (hd : prime_ideal_with_homogeneous_conditions Γ d) (he : prime_ideal_with_homogeneous_conditions Γ e) : formula_in_context Γ fun z => nonvanishing_with_ideal_membership (c z) (d z) (e z) (G z) := by
  have y := filtered_measure K hN
  refine compactness_and_coefficient_bounds.validity_of_universal_property K y (S := fun a => {x | valuation_ring_structure (G a) x}) (pf.2 Γ J t N G hN hG).1 (Φ := fun a x => ∃ (ι : Fin (c a) → J a) (κ : Fin (c a) → Fin (N a)), eval x (det_update_col_def (G a) ι κ) ≠ 0 ∧ ∀ j, divisibility_condition_construction_data Set.univ (e a + d a)
    (Sum.elim (G a ∘ ι) fun w : Fin (e a) → Fin (N a) => ∏ i, (X (w i) - C (x (w i)))) (G a j)) fun Δ σ m x hx => ?_
  refine compactness_and_coefficient_bounds.exists_measurable K (indexed_family_pullback_along_sigma K m (morphism_to_option_family K t hc)) fun Θ τ m₁ ι hι => compactness_and_coefficient_bounds.exists_measurable K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m₁) (morphism_to_option_family K y hc)) fun Ξ ρ m₂ κ hκ => ?_
  have M := morphism_composition_predicate_morphism_family_closure K (morphism_composition_predicate_morphism_family_closure K m m₁) m₂
  have C0prime_lower_bound := analytic_shift_preservation K (x := x) (morphism_composition_predicate_morphism_family_closure K m₁ m₂) hx
  have choice_alpha_exponential_bound := value_function_pullback_along_sigma K m₂ hι
  have g2 := compactness_and_coefficient_bounds.section_map_morphism_pullback K M (G := G) hG
  exact (compactness_and_coefficient_bounds.step_construction K coeff_lift_surjective pf (indexed_family_pullback_along_sigma K M t) (G := fun z => G (σ (τ (ρ z)))) (natural_transform_pullback_morphism K M hN) g2 (natural_transform_pullback_morphism K M hc) (natural_transform_pullback_morphism K M hd) (natural_transform_pullback_morphism K M he) (x := fun z => x (τ (ρ z))) C0prime_lower_bound choice_alpha_exponential_bound hκ :)
include coeff_lift_surjective pf in
theorem compactness_and_coefficient_bounds.nilpotent_ideal_membership (hd : prime_ideal_with_homogeneous_conditions Γ d) (he : prime_ideal_with_homogeneous_conditions Γ e) : formula_in_context Γ fun z => linear_independence_and_nullstellensatz (d z) (e z) (G z) := by
  have y := filtered_measure K hN
  have s := (pf.2 Γ J t N G hN hG).1
  have a1 := compactness_and_coefficient_bounds.homogeneous_polynomial_criterion K coeff_lift_surjective y hN (nat_val_add K he (const_nat_is_pred 1)) (fun a g => (∀ x, valuation_ring_structure (G a) x → ∀ l l', x l' ^ e a * eval x (g l) = x l ^ e a * eval x (g l')) →
    ∃ f : Fin (N a) → ℂ, ∀ x, valuation_ring_structure (G a) x → ∀ l, eval x (g l) = x l ^ e a * ∑ i, f i * x i) fun Δ σ q m hq =>
      (compactness_and_coefficient_bounds.linear_map_preserves_reduction K (S := fun z => {x | valuation_ring_structure (G (σ z)) x}) (indexed_family_pullback_along_sigma K m y) (pS K m (S := fun a => {x | valuation_ring_structure (G a) x}) s) (natural_transform_pullback_morphism K m he) (g := q) hq :)
  have a2 := compactness_and_coefficient_bounds.homogeneous_polynomial_criterion K coeff_lift_surjective (unit_is_type_valued K Γ) hN hd (fun a g => (∀ x, valuation_ring_structure (G a) x → eval x (g ()) = 0) → divisibility_condition_construction_data Set.univ 0 (G a) (g ())) fun Δ σ q m hq => by
    have q0 := compactness_and_coefficient_bounds.section_map_base K (G := q) hq (commutator_N_d Δ ())
    have box_power := compactness_and_coefficient_bounds.vanishing_lifting K (S := fun z => {x | valuation_ring_structure (G (σ z)) x}) (indexed_family_pullback_along_sigma K m y) (pS K m (S := fun a => {x | valuation_ring_structure (G a) x}) s) q0
    have box_scalar_multiple := coeff_lift_surjective.2.1 Δ (fun z => J (σ z)) (indexed_family_pullback_along_sigma K m t) (fun z => N (σ z)) (fun z => G (σ z)) (natural_transform_pullback_morphism K m hN) (compactness_and_coefficient_bounds.section_map_morphism_pullback K m (G := G) hG :) (fun _ => Set.univ) (fun _ => 0)
      (fun z => q z ()) (compactness_and_coefficient_bounds.unit_family_is_valid K Δ) (const_nat_is_pred 0) q0
    exact (implies_of_pred K box_power box_scalar_multiple :)
  have a0 := compactness_and_coefficient_bounds.bound_span K y (S := fun a => {x | valuation_ring_structure (G a) x}) s
  exact pred_iff_subst (and_of_pred K a0 (and_of_pred K a1 a2)) fun a => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun H g u => H (g ()) (u ()), fun H g u => H (fun _ => g) fun _ => u⟩)
end

theorem main_implication_chain_main_implication_chain_5_5 : analytic_data → equiv_main_axioms → equiv_ring_operations_closed → equiv_resultant_property := fun f coeff_lift_surjective pf _ _ _ _ t _ _ hN hG _ _ _ hc hd he =>
  ⟨compactness_and_coefficient_bounds.subst_preserves_property f.tofull_closure_structure coeff_lift_surjective pf t hN hG hc hd he, compactness_and_coefficient_bounds.nilpotent_ideal_membership f.tofull_closure_structure coeff_lift_surjective pf t hN hG hd he⟩

end ideal_saturation_main_theorems.E
