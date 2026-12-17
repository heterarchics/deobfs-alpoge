import Proofs.ackermann_tower_properties
import Proofs.bounded_rational_decomposition

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.growth_degree_bounds_2
open MvPolynomial almost_complex_lattice_automorphic.Z
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
theorem exists_rational_near (property_N : matrix_quadratic_form_bounds.F.structural_axioms) (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (f1 : matrix_quadratic_form_bounds.F.poly_q) (p1 : matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.poly_q) : condition_B := fun s κ _ η I R _ n pre a b C o g => by
  have c : (algebraic_closure_Q_in_C : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ m => mem_algebraicClosure_iff.1 m
  have l : (2 * R ^ R + 1) * (R + 1) ^ 4 ≤ A 2 R := by
    have := nat_poly_bound_growth_bound_predicates (a := R) (b := R) (k := R) (by omega) (by omega)
    have := nat_poly_bound_growth_bound_predicates (a := R + 1) (b := R) (k := 2) (by omega) (by omega)
    refine le_trans ?_ (nat_poly_bound_growth_bound_predicates (a := A 1 R + 3) (b := A 1 R) (k := 4) le_rfl (by nlinarith))
    rw [show (R + 1) ^ 4 = ((R + 1) ^ 2) ^ 2 by ring, pow_add _ 2 2]
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨a', b', u, v, w⟩ := @proportional_entries_from _ _ _ _ R n I _ ((f1 κ algebraic_closure_Q_in_C η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))) _ c
    (fun _ h => h.1) (fun E e => (property_N E e).2 s) (fun t i => ((a2 algebraic_closure_Q_in_C c.to_subtype).1 s _ _ pre.1.algebraicClosure i.algebraicClosure).elim
      fun τ h => ⟨τ ∘ η, zariski_closure_membership_iff.2 fun Q e => (comp_aeval_apply η (⟨τ.toRingHom, fun z => h.1 _ z.2⟩ : ℂ →ₐ[algebraic_closure_Q_in_C] ℂ) Q).symm.trans
        (by rw [e, map_zero]), funext h.2⟩)
    (fun j => (pre.2 j).imp fun Q q => ⟨fun z => q.2.2 (by rw [z, map_zero, map_zero]), (p1 _ Q _ _ q.1).1,
      fun m => by rw [coeff_map]; exact intCast_mem algebraic_closure_Q_in_C _, by
        rw [eval_map, eval₂_rename, ← q.2.1]
        exact congrArg (eval₂ _ · Q) (funext fun o => by cases o <;> rfl)⟩) a b C o g
  exact ⟨a', b', u.trans l, v.trans l, w⟩
end fast_growing_bounds_algebraic.Z.growth_degree_bounds_2
