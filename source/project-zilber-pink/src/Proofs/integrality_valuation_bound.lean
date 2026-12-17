import Mathlib
import Proofs.derivation_extension_norms
import Proofs.add_valuation_conversion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.norm_valuation_estimates

open Polynomial IntermediateField elliptic_torsion_conjecture.M.valuation_subring_residue

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem integrality_from_valuation_bound_norm_valuation_estimates {entropy_bound_function K : Type} [Field entropy_bound_function] [CharZero entropy_bound_function] [Field K] [Algebra entropy_bound_function K]
    {s : K} (hK : FiniteDimensional entropy_bound_function⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := entropy_bound_function) s v π →
      0 ≤ v y) :
    IsIntegral (Algebra.adjoin entropy_bound_function {s}) y := by
  classical
  let A := Algebra.adjoin entropy_bound_function {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton entropy_bound_function s⟩ : A) : entropy_bound_function[X] →ₐ[entropy_bound_function] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin entropy_bound_function {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap entropy_bound_function K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A entropy_bound_function⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension entropy_bound_function⟮s⟯ K
  have h_single_le_sum : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← add_valuation_nonneg_iff_le_one]
    refine hy (of_multiplicative_to_add_valuation (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := h_single_le_sum P (algebraMap entropy_bound_function A c)
      have h2 := h_single_le_sum P (algebraMap entropy_bound_function A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap entropy_bound_function K c) * P.valuation K (algebraMap entropy_bound_function K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap entropy_bound_function K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [add_valuation_coercion_eq, valuation_to_add_valuation, this]; simp
    · rw [add_valuation_nonneg_iff_le_one]
      exact h_single_le_sum P ⟨s, Algebra.self_mem_adjoin_singleton entropy_bound_function s⟩
    · rw [add_valuation_coercion_eq, valuation_to_add_valuation, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  exact hr ▸ r.2

end elliptic_torsion_conjecture.X.norm_valuation_estimates
