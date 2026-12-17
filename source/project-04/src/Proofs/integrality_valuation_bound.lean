import Mathlib
import Proofs.derivation_extension_norms
import Proofs.add_valuation_conversion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.norm_valuation_estimates

open Polynomial IntermediateField elliptic_torsion_conjecture.M.valuation_subring_residue

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem integrality_from_valuation_bound_norm_valuation_estimates {sum_lo_sq_times K : Type} [Field sum_lo_sq_times] [CharZero sum_lo_sq_times] [Field K] [Algebra sum_lo_sq_times K]
    {s : K} (hK : FiniteDimensional sum_lo_sq_times⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := sum_lo_sq_times) s v π →
      0 ≤ v y) :
    IsIntegral (Algebra.adjoin sum_lo_sq_times {s}) y := by
  classical
  let A := Algebra.adjoin sum_lo_sq_times {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton sum_lo_sq_times s⟩ : A) : sum_lo_sq_times[X] →ₐ[sum_lo_sq_times] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin sum_lo_sq_times {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap sum_lo_sq_times K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A sum_lo_sq_times⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension sum_lo_sq_times⟮s⟯ K
  have h_single_le_sum : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← add_valuation_nonneg_iff_le_one]
    refine hy (of_multiplicative_to_add_valuation (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := h_single_le_sum P (algebraMap sum_lo_sq_times A c)
      have h2 := h_single_le_sum P (algebraMap sum_lo_sq_times A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap sum_lo_sq_times K c) * P.valuation K (algebraMap sum_lo_sq_times K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap sum_lo_sq_times K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [add_valuation_coercion_eq, valuation_to_add_valuation, this]; simp
    · rw [add_valuation_nonneg_iff_le_one]
      exact h_single_le_sum P ⟨s, Algebra.self_mem_adjoin_singleton sum_lo_sq_times s⟩
    · rw [add_valuation_coercion_eq, valuation_to_add_valuation, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  exact hr ▸ r.2

end elliptic_torsion_conjecture.X.norm_valuation_estimates
