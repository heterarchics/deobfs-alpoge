import Proofs.denominator_integrality_equiv

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rational_polynomial_bounds
open almost_complex_lattice_automorphic
variable {R : ℕ}
theorem rational_to_real_bound {q : ℚ} (h : (theta_function_properties_trace_identities_and_valuation_bounds q).p R) : vanishing_ideal_cone_geometry R (q : ℝ) := (prop_implies_succ h).imp fun P p => ⟨p.1, p.2.1, p.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom q P).trans (by rw [p.2.2.2, map_zero])⟩
theorem fiber_set_bounded_dependence_structure {D : data_bundle_almost_complex_lattice_automorphic} (h : (theta_function_properties_trace_identities_and_valuation_bounds D).p R) : D.n ≤ R ∧ ∀ i j k, |ad D.L ℤ (Pi.single i 1) j k| ≤ R :=
  ⟨(property_iff.1 h).2.1.1, fun i j k => by
    rw [ad, Finset.sum_eq_single i (fun b _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
    exact (property_iff.1 h).2.1.2 i j k⟩
theorem mv_poly_height_bound_mono {σ : Type} {P : MvPolynomial σ ℚ} {R' : ℕ} (h : analytic_path_structure R P) (l : R ≤ R') : analytic_path_structure R' P := ⟨h.1.trans l, (lift_family_to P.coeff).mono h.2 l⟩
theorem ceiling_bound_with_powers [Sc] {ι : Type} [Fintype ι] (S : bound_predicate) (k : ℕ) (f : ι → ℕ) (h : ∀ x, shift_le_x S (theta_function_properties_trace_identities_and_valuation_bounds (f x)) k) : root_system_parameters S k theta_function_properties_trace_identities_and_valuation_bounds fun C => ∀ x, f x ≤ C :=
  .intro (Finset.univ.sup f) (b := ⟨fun R s => show _ ≤ _ from Finset.sup_le fun x _ => (h x).le R s⟩) fun x => Finset.le_sup (f := f) (Finset.mem_univ x)
end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rational_polynomial_bounds
