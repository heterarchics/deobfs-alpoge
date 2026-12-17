module
public import Proofs.derivation_height_basis

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.valuations_heights
open MvPolynomial

theorem exists_valuation_preserving_aeval {k K F n : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (ξ : n → K) (x : n → F) (hx : ∀ p : MvPolynomial n k, aeval ξ p = 0 → aeval x p = 0)
    (q : MvPolynomial n k) (hq : aeval x q ≠ 0) :
    ∃ z : bounded_height_framework.V.pointed_stalk_hom K F, (aeval ξ q)⁻¹ ∈ z.A ∧ ∀ p : MvPolynomial n k, aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval x p := by
  classical
  have h_aeval_eq_q : aeval ξ q ≠ 0 := fun h => hq (hx q h)
  let L := Localization.Away q
  let away_lift_hom : L →+* K := IsLocalization.Away.lift q (g := (aeval ξ).toRingHom) (isUnit_iff_ne_zero.mpr h_aeval_eq_q)
  let lifted_ring_hom : L →+* F := IsLocalization.Away.lift q (g := (aeval x).toRingHom) (isUnit_iff_ne_zero.mpr hq)
  have hY : ∀ a, away_lift_hom (algebraMap _ L a) = aeval ξ a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hX : ∀ a, lifted_ring_hom (algebraMap _ L a) = aeval x a := fun a => IsLocalization.Away.lift_eq _ _ a
  have existence_of_differentiable_determinant_function : RingHom.ker away_lift_hom.rangeRestrict ≤ RingHom.ker lifted_ring_hom := by
    intro h hh
    rw [RingHom.mem_ker] at hh ⊢
    have hh' : away_lift_hom h = 0 := by
      have := congrArg Subtype.val hh
      simpa using this
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj q h
    have h_decomp_15 := congrArg away_lift_hom ha
    have h_analytic_at := congrArg lifted_ring_hom ha
    rw [map_mul, hh', zero_mul, hY] at h_decomp_15
    have ha0 : aeval x a = 0 := hx a h_decomp_15.symm
    rw [map_mul, map_pow, hX, hX, ha0] at h_analytic_at
    exact (mul_eq_zero.mp h_analytic_at).resolve_right (pow_ne_zero _ hq)
  let φ : away_lift_hom.range →+* F := away_lift_hom.rangeRestrict.liftOfSurjective away_lift_hom.rangeRestrict_surjective ⟨lifted_ring_hom, existence_of_differentiable_determinant_function⟩
  have hφ : ∀ a, φ (away_lift_hom.rangeRestrict a) = lifted_ring_hom a := fun a =>
    RingHom.liftOfSurjective_comp_apply _ _ _ a
  refine ⟨⟨away_lift_hom.range, φ⟩, ⟨IsLocalization.Away.invSelf q, ?_⟩, fun p => ⟨⟨algebraMap _ L p, hY p⟩, ?_⟩⟩
  · have h1 : aeval ξ q * away_lift_hom (IsLocalization.Away.invSelf q) = 1 := by
      rw [← hY, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    exact eq_inv_of_mul_eq_one_right h1
  · have hmem : aeval ξ p ∈ away_lift_hom.range := ⟨algebraMap _ L p, hY p⟩
    simp only [bounded_height_framework.V.pointed_stalk_hom.val, dif_pos hmem]
    have : (⟨aeval ξ p, hmem⟩ : away_lift_hom.range) = away_lift_hom.rangeRestrict (algebraMap _ L p) :=
      Subtype.ext (hY p).symm
    rw [this, hφ, hX]

end valuation_height_bounds_3.derivation_height_main.valuations_heights
