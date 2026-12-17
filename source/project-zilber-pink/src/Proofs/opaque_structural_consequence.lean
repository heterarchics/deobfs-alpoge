import Proofs.valuation_subring_separation_2
import Proofs.iterated_bound_helpers

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.dependence_transfer
open MvPolynomial almost_complex_lattice_automorphic.Z fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (integer_matrix_properties Indep)

theorem opaque_consequence (property_N : matrix_quadratic_form_bounds.F.structural_axioms) : auxiliary_field_reduction := by
  classical
  intro κ _ x f R g al hf
  obtain ⟨i, hi, I, p, m⟩ := trivial_iteration_bounds.bounded_iteration_property_trivial κ x f R g fun n => (cubic_bound_by_quadratic n).trans (hf n)
  let e := I.equivFin
  obtain ⟨t, ht⟩ := (property_N algebraic_closure_Q_in_C ((Algebraic.countable ℚ ℂ).mono fun x u => mem_algebraicClosure_iff.1 u)).2 I.card
  have root_group_element : ∀ j, x j ∈ algebraic_closure_Q_in_C := fun j => mem_algebraicClosure_iff.2 (al j)
  obtain ⟨S, G, s, H⟩ := gen algebraic_closure_Q_in_C (ht.comp e e.injective) fun i => ⟨x i, root_group_element i⟩
  have o : ∀ {a b}, (a, b) ∈ S → ∀ P : MvPolynomial (Option I) ℤ, (aeval (fun o : Option I => o.elim a (t ∘ e)) P,
      aeval (fun o : Option I => o.elim b fun i => x i) P) ∈ S := fun u => parameterized_level_map (Option.forall.2 ⟨u, s⟩)
  have v : ∀ (P : MvPolynomial (Option I) ℤ) a, ((optionEquivLeft ℤ I P).map (aeval (R := ℤ) (t ∘ e)).toRingHom).eval a =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [Polynomial.eval_map, (opt _ a P).1]
    exact congrArg (fun w => aeval (fun o : Option I => o.elim a w) P) (funext (aeval_X _))
  choose η r1 r2 using fun j => H ((optionEquivLeft ℤ I (p j)).map (aeval (R := ℤ) (t ∘ e)).toRingHom) _ (root_group_element j) _
    (by rw [v, ← (m.root j).1]; exact o (G.2 _ (root_group_element j)) _)
    (by rw [Polynomial.derivative_map, (opt (RingHom.id _) 0 _).2, v]; exact o (G.2 _ (root_group_element j)) _) (m.root j).2
  simp only [v] at r1
  have q : η ∘ (fun a => (e.symm a).1) = t := funext fun a => by simpa [m.bas, sub_eq_zero] using r1 (e.symm a)
  have w : ∀ (P : MvPolynomial (Option I) ℤ) a, aeval (fun o : Option _ => o.elim a t) (rename (Option.map e) P) =
      aeval (fun o : Option I => o.elim a (t ∘ e)) P := fun P a => by
    rw [aeval_rename]; exact congrArg (aeval · P) (funext (Option.forall.2 ⟨rfl, fun _ => rfl⟩))
  have l : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 1 (f^[i] R) ≤ A 1 (f^[i] R) := (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le).trans (cubic_bound_by_quadratic _)
  refine ⟨i, hi, _, fun a => (e.symm a).1, η, ⟨q ▸ ht.restrictScalars (algebraMap ℚ algebraic_closure_Q_in_C).injective, fun j => q ▸
    ⟨rename (Option.map e) (p j), monotone_in_parameters_valuation_subring_separation_2 (rename_preserves_coeff_bound (m.sz j) _) l (pow_le_pow_right₀ one_le_two l) (by positivity), (w _ _).trans (r1 j),
      fun z => (m.root j).2 (G.1 _ ?_)⟩⟩, x_var_high G r2, fun P u z => rename_injective _ e.symm.injective
        ((m.ind _ (rename_preserves_coeff_bound u _) ((aeval_rename _ _ _).trans z)).trans (map_zero _).symm)⟩
  rw [show pderiv none (rename (Option.map e) (p j)) = _ from pderiv_rename (Option.map_injective e.injective) none _, w] at z
  exact z ▸ o (r2 j) _

end fast_growing_bounds_algebraic.Z.dependence_transfer
