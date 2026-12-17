import Proofs.transfer_principle_families
import Proofs.predicate_morphism_closure

set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.bounded_quantifier_satisfaction_transfer
open MvPolynomial analytic_box_measure_dynamics.A arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure
section
variable (K : full_closure_structure) {Γ Δ Θ : low_rank_decomposition_circuit_complexity_encoding_3} {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] {n : Γ.α → ℕ} {σ : Δ.α → Γ.α}
include K
theorem lift_mv_poly (s : homogeneous_injective_system Γ Δ σ) {τ : Θ.α → Δ.α} (t : homogeneous_injective_system Δ Θ τ) : homogeneous_injective_system Γ Θ fun b => σ (τ b) := relation_compose K s t
theorem morphism_lift_with_section (s : homogeneous_injective_system Γ Δ σ) {v : ∀ b, ι (σ b)} (h : flatness_data Δ v) : homogeneous_injective_system (Γ.index_reindexing_map ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ s).2.1 v h
theorem morphism_to_option_family (t : adic_completion_fundamentals Γ ι) (h : prime_ideal_with_homogeneous_conditions Γ n) : adic_completion_fundamentals Γ fun a => Fin (n a) → Option (ι a) := ((K.bprime_vanishes_on_shifted_rep Γ _ ι n).2.2.1 ((K.bprime_vanishes_on_shifted_rep Γ ι ι n).2.2.1 t).1).2.1 h
theorem row {x : ∀ a, κ a × ι a → ℂ} (h : vec_2 Γ x) : vec_2 (Γ.index_reindexing_map κ) fun z i => x z.1 (z.2, i) := by
  have s := left_projection_relation K (Γ.index_reindexing_map κ) fun z => ι z.1
  exact (analytic_apply_shift K (lift_mv_poly K (left_projection_relation K Γ κ) s) h (v := fun b => (b.1.2, b.2)) (vec_val_pair K (value_function_pullback_along_sigma K s (snd_on_left_injection K Γ κ)) (snd_on_left_injection K (Γ.index_reindexing_map κ) fun z => ι z.1) :) :)
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ)
include t t'
theorem R_zero_function {P : ∀ a, κ a → place_type_measure_minkowski_constructions (ι a)} (p : transcendence_period_bounds (Γ.index_reindexing_map κ) fun z => P z.1 z.2) : valuation_compatible_data Γ fun a => {x | ∀ i, eval x (P a i) = 0} := by
  have s := index_map_apply K Γ ι
  have s' := left_projection_relation K (Γ.element_family_pullback_morphism ι) fun z => κ z.1
  have q := analytic_shift K (morphism_lift_with_section K (lift_mv_poly K s s') (snd_on_left_injection K (Γ.element_family_pullback_morphism ι) fun z => κ z.1)) p
  have x := analytic_shift_preservation K s' (val_zero_is_zero_valuation_transfer_and_valuation_properties K Γ ι)
  have y := indexed_family_pullback_along_sigma K (lift_mv_poly K s s') t
  have z := eq K (approx_eq_base_case K y q x) (constant_bound_in_T K _)
  exact (prop_val_forall_sigma_left K (indexed_family_pullback_along_sigma K s t') z :)
theorem transcendence_basis_ratio_clearing (hn : prime_ideal_with_homogeneous_conditions Γ n) (Φ : ∀ a, (κ a → place_type_measure_minkowski_constructions (ι a)) → Prop)
    (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ P : ∀ b, κ (σ b) → place_type_measure_minkowski_constructions (ι (σ b)), (transcendence_period_bounds (Δ.index_reindexing_map fun b => κ (σ b)) fun z => P z.1 z.2) → formula_in_context Δ fun b => Φ (σ b) (P b)) :
    formula_in_context Γ fun a => ∃ P : κ a → place_type_measure_minkowski_constructions (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P := by
  have w := ((K.map_aeval_2 Γ ι t).1 n hn).1
  have s := index_map_apply K Γ fun a => κ a × (Fin (n a) → Option (ι a))
  have s' := lift_mv_poly K s (left_projection_relation K (Γ.element_family_pullback_morphism fun a => κ a × (Fin (n a) → Option (ι a))) fun z => κ z.1)
  have x := row K (κ := fun z => κ z.1) (ι := fun z => Fin (n z.1) → Option (ι z.1)) (Γ := Γ.element_family_pullback_morphism fun a => κ a × (Fin (n a) → Option (ι a))) (val_zero_is_zero_valuation_transfer_and_valuation_properties K Γ _)
  have q := ((K.map_aeval_2 _ _ (indexed_family_pullback_along_sigma K s' t)).1 _ (value_function_pullback_along_sigma K s' hn)).2.1 _ x
  have r := h _ _ s (fun z k => mv_poly_from_option_function fun u => z.2 (k, u)) q
  refine pred_iff_subst (fin4_to_finsupp K (fin_suffix K t' (morphism_to_option_family K t hn)) r) fun a => ⟨fun ⟨P, d, e⟩ => ?_, fun ⟨c, e⟩ => ⟨_, fun k => (w a _).2 ⟨_, rfl⟩, e⟩⟩
  choose c hc using fun k => (w a (P k)).1 (d k)
  exact ⟨fun q => c q.1 q.2, (congrArg (Φ a) (_root_.funext hc)).mp e⟩
end

theorem property_transfer_via_surjection : transfer_principle_families.transfer_principle_statement_transfer_principle_families := by
  intro K Γ ι _ _ t n hn
  refine ⟨fun Φ h => (K.bdd Γ ι t n hn).1 Φ (h _ _ (left_projection_relation K Γ fun _ => ℕ) _ (snd_on_left_injection K Γ fun _ => ℕ)), fun κ _ _ Φ t' => transcendence_basis_ratio_clearing K t t' hn Φ, fun U Φ u h => ?_⟩
  exact pred_iff_subst (transcendence_basis_ratio_clearing K t (filtered_measure K hn) hn (fun a A => Φ a {x ∈ U a | ∀ i, eval x (A i) = 0}) fun Δ σ s P p =>
    h Δ σ s (fun b => {x ∈ U (σ b) | ∀ i, eval x (P b i) = 0}) (and_of_pred K (pS K s u) (R_zero_function K (indexed_family_pullback_along_sigma K s t) (indexed_family_pullback_along_sigma K s (filtered_measure K hn)) (P := P) p) :)) fun a => ⟨fun ⟨_, ⟨A, d, e⟩, f⟩ => ⟨A, d, e ▸ f⟩, fun ⟨A, d, f⟩ => ⟨_, ⟨A, d, rfl⟩, f⟩⟩
end arithmetical_definability.bounded_quantifier_satisfaction_transfer
