import Proofs.witness_data_regularity
import Proofs.section_valuation
import Proofs.finite_support_sections

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.C.uniform_scaling_bound
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.measurability_and_transfer ideal_saturation_main_theorems.E

section
variable {N r : ℕ} {J : Type} (Z Z' : Set ℂ) (e k : ℕ) (G : J → exponential_map_posdef N ℂ) (χ : exponential_map_posdef r ℂ) (a₀ : exponential_map_posdef N ℂ) (a : Fin r → exponential_map_posdef N ℂ) (f : Fin N → exponential_map_posdef r ℂ) (x : Fin N → ℂ) (t : Fin r → ℂ)
def tale_point_data : Prop := valuation_ring_structure G x ∧ eval x a₀ ≠ 0 ∧ ∀ o, eval x (a o) = eval x a₀ * t o
def embedding_conditions : Prop := eval t χ = 0 ∧ ∀ u : Fin N × Fin N, x u.1 * eval t (f u.2) = x u.2 * eval t (f u.1)
def bounded_by_m : Prop := χ ≠ 0 ∧ closure_under_ops_analytic_closure_operations Z k χ ∧ (a₀.IsHomogeneous e ∧ closure_under_ops_analytic_closure_operations Z' k a₀) ∧ (∀ o, (a o).IsHomogeneous e ∧ closure_under_ops_analytic_closure_operations Z' k (a o)) ∧ (∀ i, closure_under_ops_analytic_closure_operations Z' k (f i)) ∧
  (∀ x t, tale_point_data G a₀ a x t → embedding_conditions χ f x t) ∧ ∃ x t, tale_point_data G a₀ a x t ∧ ∃ i, eval t (f i) ≠ 0
def etale_lifting : Prop := ∃ (a : Fin r → exponential_map_posdef N ℂ) (f : Fin N → exponential_map_posdef r ℂ), bounded_by_m Z Z' e k G χ a₀ a f
end

structure graded_data_structure (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {J : Γ.α → Type} [∀ z, has_injective_code (J z)] {N : Γ.α → ℕ} (r e k : Γ.α → ℕ) (Z Z' : Γ.α → Set ℂ) (G : ∀ z, J z → exponential_map_posdef (N z) ℂ) : Prop where
  t : adic_completion_fundamentals Γ J
  N : prime_ideal_with_homogeneous_conditions Γ N
  r : prime_ideal_with_homogeneous_conditions Γ r
  e : prime_ideal_with_homogeneous_conditions Γ e
  k : prime_ideal_with_homogeneous_conditions Γ k
  Z : poly_bound_inductive Γ Z
  Z' : poly_bound_inductive Γ Z'
  G : approximation_transfer_3 Γ G

variable (K : full_closure_structure) (coeff_lift_surjective : equiv_main_axioms) (pf : equiv_ring_operations_closed) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, has_injective_code (J z)] {N r e k : Γ.α → ℕ} {Z Z' : Γ.α → Set ℂ} {G : ∀ z, J z → exponential_map_posdef (N z) ℂ}
  {χ : ∀ z, exponential_map_posdef (r z) ℂ} {a₀ : ∀ z, exponential_map_posdef (N z) ℂ} {a : ∀ z, Fin (r z) → exponential_map_posdef (N z) ℂ} {f : ∀ z, Fin (N z) → exponential_map_posdef (r z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {t : ∀ z, Fin (r z) → ℂ}
include K
theorem graded_data_structure.power_basis_from_adjoin (h : graded_data_structure Γ r e k Z Z' G) (w : homogeneous_injective_system Γ Δ σ) : graded_data_structure Δ (fun b => r (σ b)) (fun b => e (σ b)) (fun b => k (σ b)) (fun b => Z (σ b)) (fun b => Z' (σ b)) fun b => G (σ b) :=
  ⟨indexed_family_pullback_along_sigma K w h.t, natural_transform_pullback_morphism K w h.N, natural_transform_pullback_morphism K w h.r, natural_transform_pullback_morphism K w h.e, natural_transform_pullback_morphism K w h.k, (pS K w h.Z :), (pS K w h.Z' :), (compactness_and_coefficient_bounds.section_map_morphism_pullback K w h.G :)⟩
include coeff_lift_surjective in
theorem zero_section_properties (hN : prime_ideal_with_homogeneous_conditions Γ N) (morphism_evaluation_at_points : poly_bound_inductive Γ Z) (h : transcendence_period_bounds Γ a₀) (hk : prime_ideal_with_homogeneous_conditions Γ k) : (formula_in_context Γ fun z => closure_under_ops_analytic_closure_operations (Z z) (k z) (a₀ z)) ∧ (formula_in_context Γ fun z => (a₀ z).IsHomogeneous (k z)) ∧ formula_in_context Γ fun z => a₀ z = 0 :=
  ((coeff_lift_surjective.1 Γ _ (filtered_measure K hN)).2 Z a₀ k morphism_evaluation_at_points h hk).2
include pf
theorem ev (hN : prime_ideal_with_homogeneous_conditions Γ N) (h : transcendence_period_bounds Γ a₀) (hx : vec_2 Γ x) : bounded_degree_condition_witness_weighted_valuation Γ fun z => eval (x z) (a₀ z) := ((pf.1 Γ _ (filtered_measure K hN)).2.2.1 a₀ a₀ h h).2.2.2.2 x hx
theorem relation_and_nonvanishing_section (h : graded_data_structure Γ r e k Z Z' G) (hχ : transcendence_period_bounds Γ χ) (hf : approximation_transfer_3 Γ f) (hx : vec_2 Γ x) (ht : vec_2 Γ t) : (formula_in_context Γ fun z => embedding_conditions (χ z) (f z) (x z) (t z)) ∧ formula_in_context Γ fun z => ∃ i, eval (t z) (f z i) ≠ 0 := by
  have v : vec_2 Γ fun z i => eval (t z) (f z i) := measurable_dependent_composition_criterion K fun _ _ w _ hi => ev K pf (natural_transform_pullback_morphism K w h.r) (compactness_and_coefficient_bounds.project_to_tail K w hf hi) (analytic_shift_preservation K w ht :)
  exact ⟨and_of_pred K (eq K (ev K pf h.r hχ ht) (constant_bound_in_T K Γ)) (forall_measurable K (fin_suffix K (filtered_measure K h.N) (filtered_measure K h.N)) (Φ := fun z u => x z u.1 * eval (t z) (f z u.2) = x z u.2 * eval (t z) (f z u.1))
    fun _ _ w _ hu => eq K (sigma_fst_U K (analytic_apply_shift K w hx (measurable_pair_projections K hu).1 :) (analytic_apply_shift K w v (measurable_pair_projections K hu).2 :)) (sigma_fst_U K (analytic_apply_shift K w hx (measurable_pair_projections K hu).2 :) (analytic_apply_shift K w v (measurable_pair_projections K hu).1 :))),
    measurability_and_witness_data.exists_measurable K (filtered_measure K h.N) (Φ := fun z i => eval (t z) (f z i) ≠ 0) fun _ _ w _ hi => term_nat_zero K (analytic_apply_shift K w v hi :)⟩
variable [∀ z, Fintype (J z)]
theorem relation_G_section (h : graded_data_structure Γ r e k Z Z' G) (h0 : transcendence_period_bounds Γ a₀) (ha : approximation_transfer_3 Γ a) (hx : vec_2 Γ x) (ht : vec_2 Γ t) : formula_in_context Γ fun z => tale_point_data (G z) (a₀ z) (a z) (x z) (t z) :=
  and_of_pred K (and_of_pred K (analytic_not K (measurability_and_witness_data.mem_zero_locus_iff K (filtered_measure K h.N) hx)) (forall_measurable K h.t (Φ := fun z j => eval (x z) (G z j) = 0) fun _ _ w _ hj =>
    eq K (ev K pf (natural_transform_pullback_morphism K w h.N) (compactness_and_coefficient_bounds.project_to_tail K w h.G hj) (analytic_shift_preservation K w hx :)) (constant_bound_in_T K _))) (and_of_pred K (term_nat_zero K (ev K pf h.N h0 hx))
      (forall_measurable K (filtered_measure K h.r) (Φ := fun z o => eval (x z) (a z o) = eval (x z) (a₀ z) * t z o) fun _ _ w _ ho =>
        eq K (ev K pf (natural_transform_pullback_morphism K w h.N) (compactness_and_coefficient_bounds.project_to_tail K w ha ho) (analytic_shift_preservation K w hx :)) (sigma_fst_U K (prime_ideal K w (ev K pf h.N h0 hx) :) (analytic_apply_shift K w ht ho :))))
include coeff_lift_surjective
theorem mollified_bound (h : graded_data_structure Γ r e k Z Z' G) (hχ : transcendence_period_bounds Γ χ) (h0 : transcendence_period_bounds Γ a₀) (ha : approximation_transfer_3 Γ a) (hf : approximation_transfer_3 Γ f) : formula_in_context Γ fun z => bounded_by_m (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) (a z) (f z) := by
  have main_theorem_chain_3_main_implication_chains := forall_measurable K (filtered_measure K h.r) (Φ := fun z o => (a z o).IsHomogeneous (e z) ∧ closure_under_ops_analytic_closure_operations (Z' z) (k z) (a z o)) fun _ _ w _ ho =>
    and_of_pred K (zero_section_properties K coeff_lift_surjective (natural_transform_pullback_morphism K w h.N) (h.power_basis_from_adjoin K w).Z' (compactness_and_coefficient_bounds.project_to_tail K w ha ho) (natural_transform_pullback_morphism K w h.e)).2.1 (zero_section_properties K coeff_lift_surjective (natural_transform_pullback_morphism K w h.N) (h.power_basis_from_adjoin K w).Z' (compactness_and_coefficient_bounds.project_to_tail K w ha ho) (natural_transform_pullback_morphism K w h.k)).1
  have hypotheses_implication_chain := forall_measurable K (filtered_measure K h.N) (Φ := fun z i => closure_under_ops_analytic_closure_operations (Z' z) (k z) (f z i)) fun _ _ w _ hi => (zero_section_properties K coeff_lift_surjective (natural_transform_pullback_morphism K w h.r) (h.power_basis_from_adjoin K w).Z' (compactness_and_coefficient_bounds.project_to_tail K w hf hi) (natural_transform_pullback_morphism K w h.k)).1
  have e6_weight_finset := to_algebra_object K (filtered_measure K h.N) (Φ := fun z x => ∀ t, tale_point_data (G z) (a₀ z) (a z) x t → embedding_conditions (χ z) (f z) x t) fun _ σ w x hx =>
    to_algebra_object K (filtered_measure K (natural_transform_pullback_morphism K w h.r)) (Φ := fun b t => tale_point_data (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t → embedding_conditions (χ (σ b)) (f (σ b)) (x b) t) fun _ _ w' _ ht =>
      have m := morphism_composition_predicate_morphism_family_closure K w w'
      implies_of_pred K (relation_G_section K pf (h.power_basis_from_adjoin K m) (analytic_shift K m h0 :) (compactness_and_coefficient_bounds.section_map_morphism_pullback K m ha :) (analytic_shift_preservation K w' hx :) ht) (relation_and_nonvanishing_section K pf (h.power_basis_from_adjoin K m) (analytic_shift K m hχ :) (compactness_and_coefficient_bounds.section_map_morphism_pullback K m hf :) (analytic_shift_preservation K w' hx :) ht).1
  have e7_weight_finset := a2_2 K (filtered_measure K h.N) (Φ := fun z x => ∃ t, tale_point_data (G z) (a₀ z) (a z) x t ∧ ∃ i, eval t (f z i) ≠ 0) fun _ σ w x hx =>
    a2_2 K (filtered_measure K (natural_transform_pullback_morphism K w h.r)) (Φ := fun b t => tale_point_data (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t ∧ ∃ i, eval t (f (σ b) i) ≠ 0) fun _ _ w' _ ht =>
      have m := morphism_composition_predicate_morphism_family_closure K w w'
      and_of_pred K (relation_G_section K pf (h.power_basis_from_adjoin K m) (analytic_shift K m h0 :) (compactness_and_coefficient_bounds.section_map_morphism_pullback K m ha :) (analytic_shift_preservation K w' hx :) ht) (relation_and_nonvanishing_section K pf (h.power_basis_from_adjoin K m) (analytic_shift K m hχ :) (compactness_and_coefficient_bounds.section_map_morphism_pullback K m hf :) (analytic_shift_preservation K w' hx :) ht).2
  have c := zero_section_properties K coeff_lift_surjective h.r h.Z hχ h.k
  have s := and_of_pred K (analytic_not K c.2.2) (and_of_pred K c.1 (and_of_pred K (and_of_pred K (zero_section_properties K coeff_lift_surjective h.N h.Z' h0 h.e).2.1 (zero_section_properties K coeff_lift_surjective h.N h.Z' h0 h.k).1) (and_of_pred K main_theorem_chain_3_main_implication_chains (and_of_pred K hypotheses_implication_chain (and_of_pred K e6_weight_finset e7_weight_finset)))))
  exact s
theorem box_scalar_multiple (h : graded_data_structure Γ r e k Z Z' G) (hχ : transcendence_period_bounds Γ χ) (h0 : transcendence_period_bounds Γ a₀) : formula_in_context Γ fun z => etale_lifting (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) := by
  have s := coeff_lift_surjective.2.2 Γ (fun z => Fin (r z)) (filtered_measure K h.r) N k (fun z a => ∃ f : Fin (N z) → exponential_map_posdef (r z) ℂ, (∀ i, (f i).totalDegree ≤ k z) ∧
      bounded_by_m (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) a f) h.N h.k fun Δ σ a w ha =>
    coeff_lift_surjective.2.2 Δ (fun b => Fin (N (σ b))) (filtered_measure K (natural_transform_pullback_morphism K w h.N)) (fun b => r (σ b)) (fun b => k (σ b))
      (fun b f => bounded_by_m (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ (σ b)) (a₀ (σ b)) (a b) f) (natural_transform_pullback_morphism K w h.r) (natural_transform_pullback_morphism K w h.k) fun _ _ _ w' hf =>
        mollified_bound K coeff_lift_surjective pf (h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w')) (analytic_shift K (morphism_composition_predicate_morphism_family_closure K w w') hχ :) (analytic_shift K (morphism_composition_predicate_morphism_family_closure K w w') h0 :) (compactness_and_coefficient_bounds.section_map_morphism_pullback K w' ha :) hf
  exact pred_iff_subst s fun z => ⟨fun ⟨a, f, u⟩ => ⟨a, fun o => (u.2.2.2.1 o).2.1, f, fun i => (u.2.2.2.2.1 i).1, u⟩, fun ⟨a, _, f, _, u⟩ => ⟨a, f, u⟩⟩
theorem complex_expression_le_bound (h : graded_data_structure Γ r e k Z Z' G) : formula_in_context Γ fun z => ∃ (χ : exponential_map_posdef (r z) ℂ) (a₀ : exponential_map_posdef (N z) ℂ), etale_lifting (Z z) (Z' z) (e z) (k z) (G z) χ a₀ := by
  have s := coeff_lift_surjective.2.2 Γ (fun _ => Unit) (unit_is_type_valued K Γ) r k (fun z χ => ∃ a₀ : Unit → exponential_map_posdef (N z) ℂ, (∀ i, (a₀ i).totalDegree ≤ k z) ∧
      etale_lifting (Z z) (Z' z) (e z) (k z) (G z) (χ ()) (a₀ ())) h.r h.k fun Δ σ χ w hχ =>
    coeff_lift_surjective.2.2 Δ (fun _ => Unit) (unit_is_type_valued K Δ) (fun b => N (σ b)) (fun b => k (σ b))
      (fun b a₀ => etale_lifting (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ b ()) (a₀ ())) (natural_transform_pullback_morphism K w h.N) (natural_transform_pullback_morphism K w h.k) fun Θ _ _ w' h0 =>
        box_scalar_multiple K coeff_lift_surjective pf (h.power_basis_from_adjoin K (morphism_composition_predicate_morphism_family_closure K w w')) (compactness_and_coefficient_bounds.project_to_tail K w' hχ (commutator_N_d Θ ()) :) (compactness_and_coefficient_bounds.section_map_base K h0 (commutator_N_d Θ ()) :)
  exact pred_iff_subst s fun z => ⟨fun ⟨χ, a₀, a, f, u⟩ => ⟨fun _ => χ, fun _ => u.2.1.1, fun _ => a₀, fun _ => u.2.2.1.2.1, a, f, u⟩, fun ⟨_, _, _, _, u⟩ => ⟨_, _, u⟩⟩
theorem from_avg (valuation_bound_polynomial_eval_matrix_transcendence : valuation_closure_property) {T p : Γ.α → ℕ} {y : ∀ z, Fin (T z) → ℂ} {τ : ∀ z, Fin (p z) → ℂ} (transpose_J_fromRows_identity : adic_completion_fundamentals Γ J) (hN : prime_ideal_with_homogeneous_conditions Γ N) (hr : prime_ideal_with_homogeneous_conditions Γ r) (hk : prime_ideal_with_homogeneous_conditions Γ k) (hT : prime_ideal_with_homogeneous_conditions Γ T) (hp : prime_ideal_with_homogeneous_conditions Γ p)
    (hG : approximation_transfer_3 Γ G) (hy : vec_2 Γ y) (hτ : vec_2 Γ τ) : formula_in_context Γ fun z => ∃ e ≤ k z, ∃ (χ : exponential_map_posdef (r z) ℂ) (a₀ : exponential_map_posdef (N z) ℂ),
      etale_lifting {s | primcodable_structure.Val (k z) (τ z) s} {s | polynomial_data_structure (k z) (y z) s} e (k z) (G z) χ a₀ := by
  have h : graded_data_structure Γ r k k (fun z => {s | primcodable_structure.Val (k z) (τ z) s}) (fun z => {s | polynomial_data_structure (k z) (y z) s}) G := ⟨transpose_J_fromRows_identity, hN, hr, hk, hk,
    clifford_algebra_representations.section_existence_from_universal K (Z := fun z => {s | primcodable_structure.Val (k z) (τ z) s}) fun Δ _ w c hc => ((valuation_bound_polynomial_eval_matrix_transcendence Δ _ (indexed_family_pullback_along_sigma K w (filtered_measure K hp) :) _ _ c (natural_transform_pullback_morphism K w hk :) (analytic_shift_preservation K w hτ :) hc).1 :),
    clifford_algebra_representations.section_existence_from_universal K (Z := fun z => {s | polynomial_data_structure (k z) (y z) s}) fun Δ _ w c hc => ((valuation_bound_polynomial_eval_matrix_transcendence Δ _ (indexed_family_pullback_along_sigma K w (filtered_measure K hT) :) _ _ c (natural_transform_pullback_morphism K w hk :) (analytic_shift_preservation K w hy :) hc).2.2 :), hG⟩
  exact bounded_nat_quantifier_transfer K hk (Φ := fun z e => ∃ (χ : exponential_map_posdef (r z) ℂ) (a₀ : exponential_map_posdef (N z) ℂ), etale_lifting {s | primcodable_structure.Val (k z) (τ z) s} {s | polynomial_data_structure (k z) (y z) s} e (k z) (G z) χ a₀) fun _ _ w _ he =>
    have h' := h.power_basis_from_adjoin K w
    complex_expression_le_bound K coeff_lift_surjective pf ⟨h'.t, h'.N, h'.r, he, h'.k, h'.Z, h'.Z', h'.G⟩

end ideal_saturation_main_theorems.C.uniform_scaling_bound
