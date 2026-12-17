module

public import Proofs.cyclotomic_pair_symmetry
import Proofs.tor_scalar_central_level

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
open Classical in
def combined_subspace (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : val_preserving_equiv_subgroup (Ω.Sub Unit) :=
  if h : t = 0 then 1 else units_to_order_iso_sub ((X.coordinate_cell a).tor p D (Units.mk0 t h))⁻¹ * X.a (unit_from_truncation a u) *
    units_to_order_iso_sub ((X.coordinate_cell a).tor p D (Units.mk0 t h))
theorem zero_exponent (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) : X.combined_subspace a u D 0 = 1 := dif_pos rfl
private theorem conjugation_formula_witt_ring_over_predicate (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    X.combined_subspace a u D t =
      units_to_order_iso_sub ((X.coordinate_cell a).tor p D t)⁻¹ * X.a (unit_from_truncation a u) * units_to_order_iso_sub ((X.coordinate_cell a).tor p D t) := by
  rw [combined_subspace, dif_neg t.ne_zero, Units.mk0_val]
theorem zero_element_witt_ring_over_predicate (a D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) : X.combined_subspace a 0 D t = 1 := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t <;> simp [zero_exponent, conjugation_formula_witt_ring_over_predicate, unit_from_truncation_zero]
theorem additive_exponent (a : ℕ) (u u' : finsupp_zmod_p_pow p m) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    X.combined_subspace a (u + u') D t = X.combined_subspace a u D t * X.combined_subspace a u' D t := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t <;> simp [zero_exponent, conjugation_formula_witt_ring_over_predicate, unit_from_truncation_additive]
  group
theorem tor_conj_wedge_action (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) (r : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) :
    units_to_order_iso_sub ((X.coordinate_cell a).tor p D r)⁻¹ * X.combined_subspace a u D t * units_to_order_iso_sub ((X.coordinate_cell a).tor p D r) =
      X.combined_subspace a u D (r * t) := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
  · simp [zero_exponent]
  rw [← Units.val_mul, mul_comm r t, conjugation_formula_witt_ring_over_predicate, conjugation_formula_witt_ring_over_predicate]
  simp only [map_mul, mul_inv_rev, map_inv]
  group
private theorem wedge_smul_zeta_single (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) {N : cost_structure p m} (h : fg_or_eventually N)
    (hN : diophantine_approximation_main_4 (Finsupp.single a 1) N) :
    X.combined_subspace a u D t • X.ζ N = units_to_order_iso_sub ((X.coordinate_cell a).tor p D t)⁻¹ • X.ζ (cyclic_permutation (unit_from_truncation a u) N) := by
  rw [conjugation_formula_witt_ring_over_predicate, mul_smul, mul_smul, torus_twist_zeta.tor_scalar_action_on_fixed (n := X.coordinate_cell a) (X.unnamed_witt_ring_over_predicate h hN),
    X.zeta_mul_action _ h]
theorem wedge_smul_zeta_fix (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) {N : cost_structure p m} (h : fg_or_eventually N)
    (hN : N ≤ hyp 1 a) : X.combined_subspace a u D t • X.ζ N = X.ζ N := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
  · rw [zero_exponent, one_smul]
  have k := torus_twist_zeta.single_a_satisfies_property hN
  rw [X.wedge_smul_zeta_single a u D t h k, torus_twist_zeta.erase_scalar_mul_fixes_set_bounded _ hN,
    torus_twist_zeta.tor_inverse_scalar_action_on_fixed (n := X.coordinate_cell a) (X.unnamed_witt_ring_over_predicate h k)]

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem wedge_zeta_basis_action (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D t • X.ζ (build_lattice_element i a b 0) = X.cyclotomic_element_construction i a b 1 D t ∧
      (X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D t)⁻¹ • X.ζ (build_lattice_element i a b 0) = X.cyclotomic_element_construction i a b (-1) D t := by
  have e := X.additive_exponent a (single_finsupp_probabilistic_independence_bounds b) (-single_finsupp_probabilistic_independence_bounds b) D t
  rw [add_neg_cancel, zero_element_witt_ring_over_predicate, eq_comm, mul_eq_one_iff_inv_eq] at e
  have f := torus_twist_zeta.annihilator_scalar_shift (i := i) h (0 : ZMod (p ^ (m + 1)))
  have g := fun u => X.wedge_smul_zeta_single a u D t (.inl (torus_twist_zeta.witt_poly_step_fg i a b 0)) (torus_twist_zeta.ghost_component_bound_witt_poly_zero _)
  rw [e, g, g, ← neg_one_smul (ZMod (p ^ (m + 1))), f, ← one_smul (ZMod (p ^ (m + 1))) (single_finsupp_probabilistic_independence_bounds b), f,
    zero_add, zero_add]
  exact ⟨rfl, rfl⟩
private theorem zeta_element_torsion_cocycle (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    X.cyclotomic_element_construction i a b s D (t * r) = units_to_order_iso_sub ((X.coordinate_cell a).tor p D r)⁻¹ • X.cyclotomic_element_construction i a b s D t := by
  simp only [cyclotomic_element_construction, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem wedge_single_property {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.divisibility_condition_algebra (Finsupp.single a 1) (build_lattice_element i a b s) :=
  torus_twist_zeta.wedge_single_property X h hs
private theorem cocycle_identity_units (s t r : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (hr : ∀ x, (s x : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) + t x = r x) :
    approx_convergence p (fun D x => ((X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹ * X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (r x) *
      (X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (s x))⁻¹) • X.ζ (build_lattice_element i a b 0)) fun _ _ => X.ζ (build_lattice_element i a b 0) := by
  refine (approx_convergence.of_equality fun D x => ?_).trans (((approx_convergence.comp (torus_twist_zeta.step_bound_from_inequality X hi h)
    fun _ x => ⟨(s x * (r x)⁻¹, t x * (r x)⁻¹), by simp [← add_mul, hr]⟩).smul fun D x =>
      (X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹ * units_to_order_iso_sub ((X.coordinate_cell a).tor p D (r x))⁻¹).trans
    (approx_convergence.of_equality fun D x => ?_))
  · have e := X.zeta_element_torsion_cocycle (i := i) (a := a) (b := b) (-1) D (r x) (s x * (r x)⁻¹)
    rw [inv_mul_cancel_right] at e
    rw [mul_smul, mul_smul, (X.wedge_zeta_basis_action h D (s x)).2, e, X.conjugation_formula_witt_ring_over_predicate a _ D (r x)]
    simp only [map_inv, mul_smul, smul_inv_smul]
  · dsimp only
    rw [mul_smul, ← X.zeta_element_torsion_cocycle, inv_mul_cancel_right, ← (X.wedge_zeta_basis_action h D (t x)).1, inv_smul_smul]
theorem cocycle_identity_nonvanishing (s t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) (hst : ∀ x, s x + t x ≠ 0) :
    approx_convergence p (fun D x => ((X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹ * X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (s x + t x) *
      (X.combined_subspace a (single_finsupp_probabilistic_independence_bounds b) D (s x))⁻¹) • X.ζ (build_lattice_element i a b 0)) fun _ _ => X.ζ (build_lattice_element i a b 0) := by
  refine approx_convergence.of_finite_fibers_x (fun x => s x = 0 ∨ t x = 0) fun j => ?_
  by_cases hj : j
  · exact approx_convergence.of_equality fun D x => by obtain e | e := x.2.mpr hj <;> simp [e, zero_exponent]
  have n (x : {x // (s x = 0 ∨ t x = 0) = j}) := not_or.1 (hj ∘ x.2.mp)
  exact X.cocycle_identity_units hi h (ι := {x // _ = j}) (fun x => .mk0 (s x) (n x).1)
    (fun x => .mk0 (t x) (n x).2) (fun x => .mk0 (s x + t x) (hst x)) fun _ => rfl
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
