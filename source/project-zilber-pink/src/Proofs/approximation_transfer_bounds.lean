import Proofs.spanning_family_axioms
import Proofs.automorphic_form_orbit
import Proofs.analytic_chart_composition
import Proofs.homogeneous_map_transfer
import Proofs.local_solution_gluing
import Proofs.analytic_continuation_vanishing
import Proofs.ackermann_valuation_transfer

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.triple_lift
open almost_complex_lattice_automorphic MvPolynomial analytic_homogeneous_polynomial_framework analytic_homogeneous_polynomial_framework.jacobian_criterion_structure pair_factorization_definitions U.main_hypotheses_bundle_automorphic_transfer_framework_2 fast_growing_bounds_algebraic.K
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

theorem homogeneous_approximation_existence_combinatorial_approximation_transfer {D : data_bundle_almost_complex_lattice_automorphic} {κ μ : Type} [Fintype κ] [Fintype μ] {θ : vec_2 D.n ℝ → κ → ℂ} (c : group_action_analytic_solution.chart_data_structure D) (analytic : AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω)
    (li : local_analytic_section_analytic_homogeneous_polynomial_framework c.Ω fun v => θ (c.pt v)) (seminorm_vanishes_on_j : analytic_fiber_preservation c.Ω fun v => θ (c.pt v)) {k R : ℕ} {a₀ : μ → MvPolynomial κ ℂ} (kappa_injective : 0 < k)
    (h : ∀ m, (a₀ m).IsHomogeneous k) (inv_apply_2 : structure_involution_properties D.X θ fun y => cauchy_approximation a₀ (θ y)) (b : growth_param_conditions R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R)
    (l : k ≤ R) (y : complex_invariance R (· ∈ differential_matrix_data D.X θ)) (y' : complex_invariance R (· ∈ differential_matrix_data D.X fun y => cauchy_approximation a₀ (θ y))) : ∃ a : μ → MvPolynomial κ ℂ,
      (∀ m, (a m).IsHomogeneous k ∧ analytic_path_structure (A 90 R) (a m)) ∧ ∀ y ∈ D.X, valid_params_probabilistic_independence_bounds (cauchy_approximation a₀ (θ y)) (cauchy_approximation a (θ y)) := by
  classical
  have i_component_plus : structure_involution_properties c.Ω (fun v => θ (c.pt v)) fun v => cauchy_approximation a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, two_pow_le_ack_three⟩ := inv_apply_2 _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => two_pow_le_ack_three _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := matrix_product_vector.homogeneous_map_transfer_property_unconditional _ κ μ c.Ω _ k a₀ c.op.1 analytic li kappa_injective h i_component_plus
  rw [image_change_of_coordinates c θ] at y
  rw [image_change_of_coordinates c fun y => cauchy_approximation a₀ (θ y)] at y'
  have z : 0 ∉ differential_matrix_data c.Ω fun v => cauchy_approximation a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (i_component_plus v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small polynomial_aeval_transfer.analytic_lift_with_order_preservation polynomial_aeval_transfer.bounded_vanishing_extends b n n' l y y' z g₀ fun γ d g x m =>
    index_type_constructor galois_approximation_bounds.neighborhood_property_conclusion galois_approximation_bounds.lift_commute_and_matrix_identity c.op.1 c.op.2.2.1 analytic.differentiableOn seminorm_vanishes_on_j kappa_injective z d g (L _ (g 0 (Metric.mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((image_change_of_coordinates c θ).le (image_membership θ m))⟩
theorem existence_of_commuting_projection {B κ ι : Type} [Fintype κ] [Fintype ι] {X : Set B} {η : B → κ → ℂ} {Z : B → ι → ℂ} {R : ℕ} (b : growth_param_conditions R) (n : Fintype.card κ ≤ R)
    (n' : Fintype.card ι ≤ R) (h : complex_invariance R (pair_in_scaled_fiber_product X η Z)) : complex_invariance (A 1 R) (· ∈ differential_matrix_data X η) := by
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card κ) 0 := ⟨n⟩
  have : sc_reaches_class (iterated_ack_right_bound b) (Fintype.card ι) 0 := ⟨n'⟩
  have : sc_reaches_class (iterated_ack_right_bound b) R 0 := ⟨le_rfl⟩
  have h1 := class_bounded_equivalence.of_exists_and_bound (s := iterated_ack_right_bound b) h
  have h2 := (class_bounded_equivalence.ex (T := base_scale_factor) (S := fun _ x z => pair_in_scaled_fiber_product X η Z (x, z)) (h := h1)).congr_pred (S' := fun _ x => x ∈ differential_matrix_data X η) fun _ x =>
    ⟨fun ⟨y, m, s, s0, e⟩ => ⟨(1 : ℂ) • Z y, y, m, s, 1, s0, one_ne_zero, Prod.ext e rfl⟩,
      fun ⟨_, y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩
  exact valuation_bound_implies_coverage b (h := h2)
section
variable {n r M R R' : ℕ} {L : structure_alt_jac n} {J J' : Fin n → ℝ} {θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem pair_iff_expanded_form : zeta_separation_structure L J θ Λ R ζ ↔ good_condition_for_theta L (affine_set L J) (good_dim L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (automorphic_equiv_definition L).1 (c i), fun j f hf => e j f ((automorphic_equiv_definition L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (automorphic_equiv_definition L).2 (e i), fun j f hf => g j f ((automorphic_equiv_definition L).1 hf)⟩, p, q, s, t⟩⟩
theorem pair_iff_alternative_form : zeta_separation_structure L J θ (tag_of L J M) R ζ ↔ presentation_data_descent_data_frobenius_lifting L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem pair_monotone_in_R (h : zeta_separation_structure L J θ Λ R ζ) (l : R ≤ R') : zeta_separation_structure L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, spectral_gap_data R P → spectral_gap_data R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem pair_membership_transfer_pair_predicate_transfer_and_bounds (m : J ∈ affine_set L J') (h : zeta_separation_structure L J θ Λ R ζ) : ∃ θ', zeta_separation_structure L J' θ' Λ R ζ ∧ span_membership_set L J' θ' = span_membership_set L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', good_condition_for_theta L (affine_set L J') (good_dim L J') (fun _ => Λ) θ' 0 R ζ ∧
      orbit_set_of_theta L (affine_set L J') (good_dim L J') θ' = orbit_set_of_theta L (affine_set L J) (good_dim L J) θ := by
    rw [← orbit_set_invariance L m, ← dimension_invariance_orbit L m]
    exact ⟨θ, pair_iff_expanded_form.1 h, rfl⟩
  exact ⟨θ', pair_iff_expanded_form.2 p, q⟩
end
theorem property_R_monotone_with_params {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ) (a := q.out) (b := q'.out)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩
theorem map_submodule_by_linear {n r : ℕ} {L : structure_alt_jac n} {J J' : Fin n → ℝ} (m : J' ∈ affine_set L J) (Θ : Fin r → period_domain_seminorm_axiom_bundle L J → ℂ) : ∃ tiling_type : Fin r → period_domain_seminorm_axiom_bundle L J' → ℂ,
    (∀ Λ R ζ, zeta_separation_structure L J' tiling_type Λ R ζ ↔ zeta_separation_structure L J Θ Λ R ζ) ∧ ∀ Λ M R, paired_relation_structure L J' tiling_type Λ M R → paired_relation_structure L J Θ Λ M R := by
  obtain ⟨tiling_type, p, q⟩ : ∃ tiling_type, orbit_set_of_theta L (affine_set L J') (good_dim L J') tiling_type = orbit_set_of_theta L (affine_set L J) (good_dim L J) Θ ∧ ∀ Λ R ζ,
      good_condition_for_theta L (affine_set L J') (good_dim L J') (fun _ => Λ) tiling_type 0 R ζ ↔ good_condition_for_theta L (affine_set L J) (good_dim L J) (fun _ => Λ) Θ 0 R ζ := by
    rw [orbit_set_invariance L m, dimension_invariance_orbit L m]
    exact ⟨Θ, rfl, fun _ _ _ => .rfl⟩
  replace p : span_membership_set L J' tiling_type = span_membership_set L J Θ := p
  have k := fun Λ R ζ => pair_iff_expanded_form.trans ((q Λ R ζ).trans pair_iff_expanded_form.symm)
  refine ⟨tiling_type, k, fun Λ M R ⟨r, θ, ξ, 𝒬, a, b, c, d⟩ => ?_⟩
  obtain ⟨θ', c1, c2⟩ := pair_membership_transfer_pair_predicate_transfer_and_bounds m (pair_iff_alternative_form.2 b)
  rw [indep_J_ackermann_dominated_approximation_5 (orbit_set_invariance L m)] at c1
  exact ⟨r, θ', ξ, 𝒬, (k ..).1 a, pair_iff_alternative_form.1 c1, c, fun y u => by rw [← p, c2]; exact d y ((orbit_set_invariance L m).ge u)⟩

end fast_growing_bounds_algebraic.transcendence_axioms_and_spanning_families.triple_lift
