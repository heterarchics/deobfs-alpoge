module
public import Proofs.dual_derivations_valuation
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open Polynomial IntermediateField.algebraAdjoinAdjoin bounded_height_framework.V.algebraic_independence_bounding

namespace integral_closure_via_monic_poly

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem ring_of_algebraically_independent_is_integrally_closed {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) :
    IsIntegrallyClosed (ring z) := by
  haveI : UniqueFactorizationMonoid (ring z) :=
    hz.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  infer_instance

def eval_int_polynomial_into_ring (z : Fin n → K) : MvPolynomial (Fin n) ℤ →+* ring z :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩

theorem eval_int_poly_factors_through_ring (z : Fin n → K) :
    (algebraMap (ring z) K).comp (eval_int_polynomial_into_ring z) = (MvPolynomial.aeval z).toRingHom :=
  MvPolynomial.ringHom_ext (fun r => by simp [eval_int_polynomial_into_ring]) fun i => by simp [eval_int_polynomial_into_ring]

theorem aeval_map_eval_int_poly_commutes (z : Fin n → K) (y : K) (P : Polynomial (MvPolynomial (Fin n) ℤ)) :
    aeval y (P.map (eval_int_polynomial_into_ring z)) = eval_poly_at_point_lift_preservation_main_theorems z y P := by
  rw [aeval_def, eval₂_map, eval_int_poly_factors_through_ring]
  rfl

theorem adjoin_subset_larger_adjoin {z : Fin n → K} {y x : K} (hx : x ∈ Algebra.adjoin (ring z) {y}) :
    x ∈ Algebra.adjoin ℚ (insert y (Set.range z)) := by
  rw [Set.insert_eq, Set.union_comm, Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hx

end integral_closure_via_monic_poly

open integral_closure_via_monic_poly in
public theorem integral_closure_via_monic_poly_result : integral_closure_via_monic_poly := by
  intro K _ _ n z y W hz hW b hb
  obtain ⟨h_nat_degree_bound_3, bounded_integral_power_and_root, -, hgen⟩ := hW
  haveI := ring_of_algebraically_independent_is_integrally_closed hz
  have hyA : IsIntegral (ring z) y :=
    ⟨W.map (eval_int_polynomial_into_ring z), h_nat_degree_bound_3.map _, by rw [← aeval_def, aeval_map_eval_int_poly_commutes, bounded_integral_power_and_root]⟩
  have primitive_recursive_primitive_recursive_approximation_3 : IsIntegral (gen z) y := hyA.tower_top
  have h_set_eq_singleton : Set.range (fun o : Option (Fin n) => o.elim y z) = Set.range z ∪ {y} := by
    ext x
    simp only [Set.mem_range, Option.exists, Option.elim, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have htop : IntermediateField.adjoin (gen z) {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← h_set_eq_singleton]
    exact hgen
  have halg : Algebra.adjoin (gen z) {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic primitive_recursive_primitive_recursive_approximation_3.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (gen z) K :=
    ⟨by rw [← Algebra.top_toSubmodule, ← halg]; exact primitive_recursive_primitive_recursive_approximation_3.fg_adjoin_singleton⟩
  have h_matrix_identity_2 := traceForm_dualSubmodule_adjoin (ring z) (gen z) halg hyA
  have hb' : b ∈ (Algebra.traceForm (gen z) K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (ring z) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    rw [Subalgebra.mem_toSubmodule] at ha
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (R := ring z) (L := gen z) (hb.mul (adjoin_le_integralClosure hyA ha)))
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨c, hc⟩
  rw [h_matrix_identity_2, Submodule.mem_smul_pointwise_iff_exists] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Subalgebra.mem_toSubmodule] at ha
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (gen z) hyA, derivative_map,
    aeval_map_algebraMap]
  obtain ⟨ν, hν⟩ := minpoly.isIntegrallyClosed_dvd hyA
    (p := W.map (eval_int_polynomial_into_ring z)) (by rw [aeval_map_eval_int_poly_commutes]; exact bounded_integral_power_and_root)
  have homogeneous_poly_deriv_at_zero : eval_poly_at_point_lift_preservation_main_theorems z y W.derivative =
      aeval y (derivative (minpoly (ring z) y)) * aeval y ν := by
    rw [← aeval_map_eval_int_poly_commutes, ← derivative_map, hν, derivative_mul, map_add, map_mul, map_mul,
      minpoly.aeval, zero_mul, add_zero]
  set c := aeval y (derivative (minpoly (ring z) y))
  have hca : c * (c⁻¹ • a) ∈ Algebra.adjoin (ring z) {y} := by
    by_cases hc : c = 0
    · rw [hc, zero_mul]; exact zero_mem _
    · rwa [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [homogeneous_poly_deriv_at_zero, mul_comm c, mul_assoc]
  exact adjoin_subset_larger_adjoin (mul_mem (aeval_mem_adjoin_singleton _ _) hca)

end bounded_height_framework.height_bound_valuation_framework
