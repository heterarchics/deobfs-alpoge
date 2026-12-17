import Proofs.hermite_normal_form_lifting
import Proofs.bounded_field_degree_2
import Proofs.factorial_unit_property
import Proofs.algebraic_lattice_property
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.torus_integral_analyticity
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.algebraic_group_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open differential_order (graded_hopf_algebra_structure discrete_valuation_structure_root_group_frobenius)
open filtration_structure_module_map_teichmuller_2 (p_adic_complete_regular Lift weight_condition_commute_frobenius)
open pade_approximation_main (project_onto_lie_g has_relatively_compact_range lattice_relation_data galois_fixed_set diagonal_twist)
variable {n l p N : ℕ} {H : graded_structure n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem local_ring_factorial_unit_condition (leaf_2 : filtration_structure_module_map_teichmuller_2.loc_global_hypotheses) (s : filtration_structure_module_map_teichmuller_2.approx_condition_A) (c₁ : ℕ) : fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds s).tower_le_prod (fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds c₁)) (fast_growing_bounds_algebraic.Y.tower_10_pow_100 2) fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ p (e : filtration_structure_module_map_teichmuller_2.Loc p), e.toapprox_condition_A = s → c < p → c₁ < p ∧ p.Prime ∧ p_adic_complete_regular p e.W ∧
    (project_onto_lie_g p e.W).IsMaximal ∧ Lift p e.sigma_on_W ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.sigma_on_W ∧ ∃ c₀, fixed_weight_structure e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → unit_separated_ring e.H R ∧ graded_hopf_algebra_structure e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.factorial_unit_implies_H_properties
  obtain ⟨b, -, hb⟩ := is_algebraic_group_decomposition _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := leaf_2.2 p e
  have property_N : fixed_weight_structure e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → unit_separated_ring e.H R ∧ graded_hopf_algebra_structure e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (factorial_unit_in_local_ring hp u (by omega)), factorial_unit_in_local_ring hp u (by omega)⟩
  have M : (project_onto_lie_g p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [project_onto_lie_g, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := differential_order.monic_polynomial_eval d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have q_bracket_bound := q (e.W.comap c).toSubring fun u => nonunit_iff_valuation_lt_one M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, index_type_constructor (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) q_bracket_bound.2.1 q_bracket_bound.2.2 property_N hμ hp, b, property_N, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end almost_complex_lattice_automorphic.torus_integral_analyticity
