import Proofs.monic_poly_decomposition

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : integral_data k d}

private theorem monic_irreducible_separable_cofinite {F : ℂ[X][X]} (hF : F.Monic) (h0 : F.natDegree ≠ 0) (hi : Irreducible F) :
    ∀ᶠ T in cofinite, (F.map (evalRingHom T)).Separable := by
  let ι := algebraMap ℂ[X] (FractionRing ℂ[X])
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hs : (F.map ι).Separable := (hF.irreducible_iff_irreducible_map_fraction_map.1 hi).separable
  have hr : F.resultant F.derivative ≠ 0 := fun h => resultant_ne_zero _ _ hs (by
    rw [derivative_map, natDegree_map_eq_of_injective hι, natDegree_map_eq_of_injective hι, resultant_map_map, h,
      map_zero])
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant F F.derivative le_rfl le_rfl (Or.inl h0)
  refine (finite_setOfPred_isRoot hr).subset fun T hT => by_contra fun kernel_nonzero => hT ?_
  have h := congrArg (Polynomial.map (evalRingHom T)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map] at h
  refine ⟨C (evalRingHom T (F.resultant F.derivative))⁻¹ * p.map (evalRingHom T),
    C (evalRingHom T (F.resultant F.derivative))⁻¹ * q.map (evalRingHom T), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm (p.map _), mul_comm (q.map _), h, ← C_mul, coe_evalRingHom,
    inv_mul_cancel₀ kernel_nonzero, C_1]

theorem separable_cofinite_from_conditions (hk : 0 < k) (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) (hu : denominator_2 u.1 φ f = 0) :
    ∀ᶠ T in cofinite, (u.F T).Separable := by
  have existence_of_differentiable_determinant_function : RingHom.ker (subst φ f) = Ideal.span {def_polynomial_from_data u} := Ideal.ext fun P => by
    rw [RingHom.mem_ker, polynomial_substitution_zero_iff_divisibility hk hφ hf hu, Ideal.mem_span_singleton]
  have hp : Prime (def_polynomial_from_data u) :=
    (Ideal.span_singleton_prime (poly_monic hk u).ne_zero).1 (existence_of_differentiable_determinant_function ▸ RingHom.ker_isPrime _)
  simpa only [poly_map_eval_eq_F] using monic_irreducible_separable_cofinite (poly_monic hk u)
    ((poly_nat_degree_eq_k hk u).trans_ne hk.ne') hp.irreducible

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
