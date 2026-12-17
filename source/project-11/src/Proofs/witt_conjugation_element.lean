module

public import Proofs.cyclotomic_pair_symmetry
import Proofs.torus_level_action

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
open Classical in
def indicator_nnreal_module_map_teichmuller (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : val_preserving_equiv_subgroup (Ω.Sub Unit) :=
  if h : t = 0 then 1 else units_to_order_iso ((X.coordinate_cell a).tor p D (Units.mk0 t h))⁻¹ * X.a (elementary_row_equiv a u) *
    units_to_order_iso ((X.coordinate_cell a).tor p D (Units.mk0 t h))
theorem conjugation_element_zero_t (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) : X.indicator_nnreal_module_map_teichmuller a u D 0 = 1 := dite_eq_left rfl
private theorem conjugation_element_nonzero_t (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    X.indicator_nnreal_module_map_teichmuller a u D t = units_to_order_iso ((X.coordinate_cell a).tor p D t)⁻¹ * X.a (elementary_row_equiv a u) * units_to_order_iso ((X.coordinate_cell a).tor p D t) := by
  rw [indicator_nnreal_module_map_teichmuller, dite_eq_right t.ne_zero, Units.mk0_val]
theorem conjugation_element_trivial_u (a D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) : X.indicator_nnreal_module_map_teichmuller a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.conjugation_element_zero_t a 0 D
  · rw [conjugation_element_nonzero_t, elementary_row_zero_trivial, map_one, mul_one, map_inv, inv_mul_cancel]
theorem conjugation_element_additive (a : ℕ) (u u' : finsupp_zmod_p_pow p m) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    X.indicator_nnreal_module_map_teichmuller a (u + u') D t = X.indicator_nnreal_module_map_teichmuller a u D t * X.indicator_nnreal_module_map_teichmuller a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [conjugation_element_zero_t, mul_one]
  · simp only [conjugation_element_nonzero_t, elementary_row_additive, map_mul, map_inv units_to_order_iso]
    group
theorem conjugation_element_torsion_action (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) (r : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :
    units_to_order_iso ((X.coordinate_cell a).tor p D r)⁻¹ * X.indicator_nnreal_module_map_teichmuller a u D t * units_to_order_iso ((X.coordinate_cell a).tor p D r) = X.indicator_nnreal_module_map_teichmuller a u D (r * t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, conjugation_element_zero_t, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [conjugation_element_nonzero_t, map_mul, map_inv units_to_order_iso]
    group
private theorem conjugation_element_smul_zeta (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) {N : cost_structure p m} (h : fg_or_eventually N)
    (hN : diophantine_approximation_main_5 (Finsupp.single a 1) N) :
    X.indicator_nnreal_module_map_teichmuller a u D t • X.ζ N = units_to_order_iso ((X.coordinate_cell a).tor p D t)⁻¹ • X.ζ (map_scalar_mult (elementary_row_equiv a u) N) := by
  rw [conjugation_element_nonzero_t, mul_smul, mul_smul, torus_twist_zeta.tor_scalar_acts_trivially (n := X.coordinate_cell a) (X.single_index_compatible_with_zeta h hN), X.action_on_zeta_equiv _ h]
theorem conjugation_element_fixes_zeta (a : ℕ) (u : finsupp_zmod_p_pow p m) (D : ℕ) (t : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {N : cost_structure p m} (h : fg_or_eventually N) (hN : N ≤ hyp 1 a) :
    X.indicator_nnreal_module_map_teichmuller a u D t • X.ζ N = X.ζ N := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [conjugation_element_zero_t, one_smul]
  · rw [X.conjugation_element_smul_zeta a u D t h (torus_twist_zeta.ghost_component_bound_single hN), torus_twist_zeta.elementary_op_preserves_subspace u hN]
    exact torus_twist_zeta.tor_inverse_scalar_acts_trivially (X.single_index_compatible_with_zeta h (torus_twist_zeta.ghost_component_bound_single hN)) D t

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem conjugation_element_zeta_plus_minus (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D t • X.ζ (lattice_elem_from_scalars i a b 0) = X.cyclotomic_element_construction i a b 1 D t ∧
    (X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D t)⁻¹ • X.ζ (lattice_elem_from_scalars i a b 0) = X.cyclotomic_element_construction i a b (-1) D t := by
  have key : ∀ q, X.indicator_nnreal_module_map_teichmuller a (q • single_finsupp_probabilistic_independence_bounds b) D t • X.ζ (lattice_elem_from_scalars i a b 0) = X.cyclotomic_element_construction i a b q D t := fun q => by
    rw [X.conjugation_element_smul_zeta _ _ _ _ (.inl (torus_twist_zeta.witt_poly_step_fg _ _ _ _)) (torus_twist_zeta.ghost_component_bound_witt_poly_zero _), torus_twist_zeta.witt_poly_shift_additivity h, zero_add, cyclotomic_element_construction]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← conjugation_element_additive, add_neg_cancel, conjugation_element_trivial_u]
private theorem zeta_element_torsion_cocycle (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    X.cyclotomic_element_construction i a b s D (t * r) = units_to_order_iso ((X.coordinate_cell a).tor p D r)⁻¹ • X.cyclotomic_element_construction i a b s D t := by
  simp only [cyclotomic_element_construction, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem zeta_element_is_unit {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) : X.divisibility_condition_algebra (Finsupp.single a 1) (lattice_elem_from_scalars i a b s) := torus_twist_zeta.zeta_element_is_unit X h hs
theorem pair_symmetry_from_inequality : X.pair_symmetry_condition i a b := torus_twist_zeta.pair_symmetry_from_inequality X hi h
private theorem coboundary_condition (s t r : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (hr : ∀ x, (s x : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) + t x = r x) :
    approx_convergence p (fun D x => ((X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹ * X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (r x) * (X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (s x))⁻¹) •
      X.ζ (lattice_elem_from_scalars i a b 0)) fun _ _ => X.ζ (lattice_elem_from_scalars i a b 0) := by
  have one : ∀ x, ((s x / r x : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) + (t x / r x : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := (((X.pair_symmetry_from_inequality hi h).comp fun _ x => ⟨(s x / r x, t x / r x), one x⟩).smul
    fun D x => units_to_order_iso ((X.coordinate_cell a).tor p D (r x))⁻¹).smul fun D x => (X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹
  refine (approx_convergence.approx_eq_gamma fun D x => ?_).trans (base.trans (.approx_eq_gamma fun D x => ?_))
  · have e := X.zeta_element_torsion_cocycle (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.conjugation_element_zeta_plus_minus h D (s x)).2, e, X.conjugation_element_nonzero_t a _ D (r x), mul_smul, mul_smul, map_inv units_to_order_iso,
      smul_inv_smul]
  · rw [← zeta_element_torsion_cocycle, div_mul_cancel, ← (X.conjugation_element_zeta_plus_minus h D (t x)).1, inv_smul_smul]
theorem teichmuller_representative_multiplicativity (s t : ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (hst : ∀ x, s x + t x ≠ 0) :
    approx_convergence p (fun D x => ((X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (t x))⁻¹ * X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (s x + t x) * (X.indicator_nnreal_module_map_teichmuller a (single_finsupp_probabilistic_independence_bounds b) D (s x))⁻¹) •
      X.ζ (lattice_elem_from_scalars i a b 0)) fun _ _ => X.ζ (lattice_elem_from_scalars i a b 0) := by
  refine approx_convergence.via_predicate_support (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases left_kernel_of_one_minus_eps : J
  · refine .approx_eq_gamma fun D x => ?_
    rcases x.2.mpr left_kernel_of_one_minus_eps with e | e <;> simp [e, conjugation_element_zero_t]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => left_kernel_of_one_minus_eps (x.2.mp e)
    exact X.coboundary_condition hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
