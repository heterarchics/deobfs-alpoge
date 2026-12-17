import Proofs.ring_aut_monomial_bound
import Proofs.algebraic_elimination_height

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem domain_quotient_transfer : transcendence_and_height_property := fun e => ⟨0, fun R _ _ V x δ 𝔇 d h => ⟨fun B k r i ar A Y a b hy =>
  existence_of_G0_under_T h combined_structural_conditions_analytic_coordinate_subalgebra fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₀ => by
  rw [integral_matrix, ← e₀] at i
  obtain ⟨Q, q0, -, pm_identity, ev_negation_identity⟩ := base_case_zero_index (tendsto_pow_zero_of_eps combined_structural_conditions_analytic_coordinate_subalgebra integral_closure_subring_membership) i
  refine (W.algebraic_closure_elimination.height_bound_iff_monic_polynomial _ _ _ _ _).2 ⟨Q, pm_identity, fun y m => ?_, fun τ p t z => ?_⟩
  · obtain ⟨χ, c1, c2⟩ := hy y m
    have := congrArg χ.toRingHom ev_negation_identity
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, e₀] at this
    rw [← c1, ← c2, ← this]
    congr 1
    exact ringHom_ext (fun a => by simp [eval2_hom_from_subring]) fun i => by simp [eval2_hom_from_subring]
  obtain ⟨χ, c⟩ := ext (Polynomial.aeval r).toRingHom (RingHom.IsIntegral.tower_top Polynomial.C _ fun u => by
    rw [show (Polynomial.aeval r).toRingHom.comp Polynomial.C = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) R from
      RingHom.ext fun a => Polynomial.aeval_C r a]
    exact Algebra.IsIntegral.isIntegral u)
    (Polynomial.eval₂RingHom (eval₂Hom τ.toRingHom p) t) fun P w => by
      obtain ⟨G, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral r) w
      rw [map_mul, ← q0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
      refine mul_eq_zero_of_left (.trans ?_ z) _
      congr 1
      exact ringHom_ext (fun a => (congrArg (eval₂Hom τ.toRingHom p) (map_C _ a)).trans (by simp; rfl))
        fun i => (congrArg (eval₂Hom τ.toRingHom p) (map_X _ i)).trans (by simp)
  have := ar τ χ fun a => by simpa [e₁] using c (.C (C a))
  rwa [show χ r = t by simpa using c .X, show χ ∘ x = p from funext fun i => by simpa [e₁] using c (.C (X i))] at this,
  fun _ _ => existence_of_coefficient_for_predicate h⟩⟩

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
