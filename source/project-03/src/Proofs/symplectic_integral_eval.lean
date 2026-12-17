module
public import Proofs.frame_trace_polynomials

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem aeval_gen_injective_Frame_3 : Function.Injective (aeval (R := F) (AdjoinSimple.gen F η.T)) :=
  transcendental_iff_injective.1 <| (transcendental_algebraMap_iff (algebraMap F⟮η.T⟯ K).injective).1
    (by rw [AdjoinSimple.algebraMap_gen]; exact η.transcendental)

private theorem ring_element_is_polynomial_eval {t : K} (ht : Transcendental F t) {u : F⟮t⟯}
    (hu : IsIntegral (Algebra.adjoin F {t}) (u : K)) : ∃ Q : F[X], aeval t Q = (u : K) := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have : UniqueFactorizationMonoid (Algebra.adjoin F {t}) := ht.uniqueFactorizationMonoid_adjoin
  have h1 : IsIntegral (Algebra.adjoin F {t}) u :=
    (isIntegral_algebraMap_iff (A := F⟮t⟯) (B := K)).1 hu
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h1
  have hmem : (a : K) ∈ (aeval t : F[X] →ₐ[F] K).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact a.2
  obtain ⟨Q, hQ⟩ := hmem
  exact ⟨Q, by rw [← ha]; exact hQ⟩

theorem inverse_aeval_gen_roundtrip (Q : F[X]) : η.mv_to_poly_equiv (aeval (AdjoinSimple.gen F η.T) Q) = Q :=
  Function.leftInverse_invFun aeval_gen_injective_Frame_3 Q

theorem aeval_gen_inverse_roundtrip {r : F⟮η.T⟯} (hr : η.is_integral_over_adjoin (r : K)) :
    aeval (AdjoinSimple.gen F η.T) (η.mv_to_poly_equiv r) = r := by
  obtain ⟨Q, hQ⟩ := ring_element_is_polynomial_eval η.transcendental hr
  refine Function.invFun_eq ⟨Q, Subtype.ext ?_⟩
  change algebraMap F⟮η.T⟯ K _ = _
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, hQ]

theorem algebraic_degree_bound {D : ℕ} {Q : F[X]} (h : η.frame_condition_D D (aeval η.T Q)) : Q.natDegree ≤ D := by
  rcases eq_or_ne Q 0 with rfl | h_log_height_nonneg_2
  · simp
  have hT : Transcendental F η.T := η.transcendental
  have valuation_subring_integral : η.T ≠ 0 := fun h0 => hT (h0 ▸ isAlgebraic_zero)
  have hTi : Transcendental F η.T⁻¹ := fun c => hT (IsAlgebraic.inv_iff.1 c)
  have hle : F⟮η.T⟯ ≤ F⟮η.T⁻¹⟯ :=
    adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self F η.T⁻¹))
  have hm : aeval η.T Q ∈ F⟮η.T⁻¹⟯ := by
    apply hle
    rw [← AdjoinSimple.algebraMap_gen F η.T, aeval_algebraMap_apply]
    exact (aeval (AdjoinSimple.gen F η.T) Q).2
  have hTm : η.T ∈ F⟮η.T⁻¹⟯ := inv_mem_iff.1 (mem_adjoin_simple_self F η.T⁻¹)
  obtain ⟨R, hR⟩ := ring_element_is_polynomial_eval (u := ⟨_, div_mem hm (pow_mem hTm D)⟩) hTi h.2
  let _ : Invertible η.T⁻¹ := invertibleOfNonzero (inv_ne_zero valuation_subring_integral)
  have hrefl := eval₂_reflect_mul_pow (algebraMap F K) η.T⁻¹ R.natDegree R le_rfl
  rw [invOf_eq_inv, inv_inv] at hrefl
  have key : aeval η.T (X ^ R.natDegree * Q) = aeval η.T (X ^ D * reflect R.natDegree R) := by
    have e : aeval η.T Q = η.T ^ D * aeval η.T⁻¹ R := by
      rw [hR]; change _ = _ * (aeval η.T Q / η.T ^ D); field_simp
    simp only [map_mul, map_pow, aeval_X]
    rw [e, aeval_def, aeval_def, ← hrefl, inv_pow]
    field_simp
  have h1 := congrArg natDegree (transcendental_iff_injective.1 hT key)
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h_log_height_nonneg_2, natDegree_X_pow] at h1
  have h2 := natDegree_mul_le (p := (X : F[X]) ^ D) (q := reflect R.natDegree R)
  have h3 := natDegree_reflect_le (N := R.natDegree) (p := R)
  rw [max_self] at h3
  rw [natDegree_X_pow] at h2
  omega

theorem trace_preserves_integrality_Frame (A : Subring K) (hA : ∀ a ∈ A, a ∈ F⟮η.T⟯) {u : K} (hu : IsIntegral A u) :
    IsIntegral A (Algebra.trace F⟮η.T⟯ K u : K) := by
  let _ : Algebra A F⟮η.T⟯ := (A.subtype.codRestrict F⟮η.T⟯ fun a => hA _ a.2).toAlgebra
  have : IsScalarTower A F⟮η.T⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact (Algebra.isIntegral_trace (L := F⟮η.T⟯) hu).algebraMap

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
