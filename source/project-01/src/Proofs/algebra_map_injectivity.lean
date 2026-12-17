module
public import Proofs.algebraic_height_bounds_setup
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.GoingUp

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3
open MvPolynomial

theorem algebra_map_injective_algebraic_height_bounds_5 (s : ℕ) : Function.Injective (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s)) := by
  intro x y h
  have h' := congrArg Subtype.val h
  have e : ∀ z, ((algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s) z : integral_closure_of_poly_in_alg_closure s) : algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) =
      algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s) (algebraMap (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) z) := fun z => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  rw [e, e] at h'
  exact IsFractionRing.injective (mv_poly_over_int s) (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) ((algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)).injective h')

theorem domain_torsion_free {R A : Type} [CommRing R] [Nontrivial R] [CommRing A] [IsDomain A]
    [Algebra R A] (h : Function.Injective (algebraMap R A)) : Module.IsTorsionFree R A :=
  ⟨fun r hr x y hxy => by
    have h0 : algebraMap R A r ≠ 0 := fun h0 => hr.ne_zero (h (h0.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at hxy
    exact mul_left_cancel₀ h0 hxy⟩

end bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3

open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 MvPolynomial in
theorem bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.algebraic_closure_surjectivity_holds : bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.dual_number_derivation_2 := by
  intro s t
  classical
  let f : mv_poly_over_int s →+* ℂ := eval₂Hom (Int.castRingHom ℂ) t
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  haveI : Algebra.IsIntegral (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s) := ⟨fun x => integralClosure.isIntegral x⟩
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := integral_closure_of_poly_in_alg_closure s) (RingHom.ker f) ⊥
    (fun a ha => by
      change algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s) a ∈ (⊥ : Ideal (integral_closure_of_poly_in_alg_closure s)) at ha
      rw [Ideal.mem_bot, ← map_zero (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s))] at ha
      rw [algebra_map_injective_algebraic_height_bounds_5 s ha]
      exact zero_mem _)
  have hQ' : Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s)) = RingHom.ker f := hQ
  haveI := hQp
  haveI : IsDomain (integral_closure_of_poly_in_alg_closure s ⧸ Q) := Ideal.Quotient.isDomain Q
  letI : Algebra (mv_poly_over_int s ⧸ Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s))) (integral_closure_of_poly_in_alg_closure s ⧸ Q) :=
    (Ideal.quotientMap Q (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s)) le_rfl).toAlgebra
  haveI : Algebra.IsIntegral (mv_poly_over_int s ⧸ Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s))) (integral_closure_of_poly_in_alg_closure s ⧸ Q) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨q, hqm, h_approx_3⟩ := integralClosure.isIntegral x
    refine ⟨q.map (Ideal.Quotient.mk _), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_comp_mk, ← Polynomial.hom_eval₂,
      h_approx_3, map_zero]⟩
  haveI : Module.IsTorsionFree (mv_poly_over_int s ⧸ Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s))) (integral_closure_of_poly_in_alg_closure s ⧸ Q) :=
    domain_torsion_free Ideal.quotientMap_injective
  haveI : Algebra.IsAlgebraic (mv_poly_over_int s ⧸ Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s))) (integral_closure_of_poly_in_alg_closure s ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  have H : ∀ a ∈ Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s)), f a = 0 := fun a ha => by
    rw [hQ'] at ha
    exact (RingHom.mem_ker).1 ha
  letI : Algebra (mv_poly_over_int s ⧸ Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s))) ℂ :=
    (Ideal.Quotient.lift (Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s))) f H).toAlgebra
  haveI : Module.IsTorsionFree (mv_poly_over_int s ⧸ Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s))) ℂ :=
    domain_torsion_free (RingHom.lift_injective_of_ker_le_ideal _ H hQ'.ge)
  let φ : (integral_closure_of_poly_in_alg_closure s ⧸ Q) →ₐ[mv_poly_over_int s ⧸ Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s))] ℂ := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun i => ?_⟩
  have e : Ideal.Quotient.mk Q (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s) (X i)) =
      algebraMap (mv_poly_over_int s ⧸ Q.comap (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s))) (integral_closure_of_poly_in_alg_closure s ⧸ Q)
        (Ideal.Quotient.mk _ (X i)) := by
    rw [RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk]
  change φ (Ideal.Quotient.mk Q (algebraMap (mv_poly_over_int s) (integral_closure_of_poly_in_alg_closure s) (X i))) = t i
  rw [e, φ.commutes, RingHom.algebraMap_toAlgebra, Ideal.Quotient.lift_mk]
  simp [f]
