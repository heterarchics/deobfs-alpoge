module
public import Proofs.localization_transfer
public import Mathlib.RingTheory.MvPolynomial.Localization

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open MvPolynomial

variable {A B K ι : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B]

private theorem mv_poly_factor_through_localization (G : MvPolynomial ι B) :
    ∃ s ∈ M, ∃ G₀ : MvPolynomial ι A, C (algebraMap A B s) * G = map (algebraMap A B) G₀ := by
  let _ : Algebra (MvPolynomial ι A) (MvPolynomial ι B) := algebraMvPolynomial
  obtain ⟨⟨G₀, ⟨_, s, hs, rfl⟩⟩, h⟩ := IsLocalization.surj (M.map (C (σ := ι))) G
  exact ⟨s, hs, G₀, by simpa [mul_comm] using h⟩

private theorem homogeneous_component_commutes_with_map_valuation_ring_division_transfer {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (G : MvPolynomial ι R) :
    homogeneousComponent n (map f G) = map f (homogeneousComponent n G) := by
  ext d
  simp [coeff_homogeneousComponent, coeff_map, apply_ite f]

theorem localization_preserves_span_and_independence_valuation_ring_division_transfer_3 : localization_preserves_span_and_independence_valuation_ring_division_transfer_2 := by
  intro A B K ι _ _ _ _ _ _ _ M _ y
  have complex_sign_to_zmod2 (G₀ : MvPolynomial ι A) : aeval y (map (algebraMap A B) G₀) = aeval y G₀ :=
    aeval_map_algebraMap B y G₀
  have hunit (s : M) : algebraMap B K (algebraMap A B s) ≠ 0 :=
    ((IsLocalization.map_units B s).map (algebraMap B K)).ne_zero
  refine ⟨le_antisymm (fun G hG => ?_) (Ideal.map_le_iff_le_comap.2 fun G₀ hG₀ => ?_), ?_⟩
  · obtain ⟨s, hs, G₀, h⟩ := mv_poly_factor_through_localization M G
    have hG₀ : G₀ ∈ kernel_eval_hom A y := by
      rw [RingHom.mem_ker] at hG ⊢
      rw [← complex_sign_to_zmod2, ← h, map_mul, hG, mul_zero]
    obtain ⟨u, hu⟩ := IsLocalization.map_units B (⟨s, hs⟩ : M)
    have hG : G = C (↑u⁻¹ : B) * map (algebraMap A B) G₀ := by
      rw [← h, ← mul_assoc, ← map_mul, ← hu, Units.inv_mul, map_one, one_mul]
    rw [hG]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hG₀)
  · simpa [RingHom.mem_ker, complex_sign_to_zmod2] using hG₀
  · intro hA G hG m
    obtain ⟨s, hs, G₀, h⟩ := mv_poly_factor_through_localization M G
    have hG₀ : aeval y G₀ = 0 := by rw [← complex_sign_to_zmod2, ← h, map_mul, hG, mul_zero]
    have key := congrArg (aeval y) (congrArg (homogeneousComponent m) h)
    rw [homogeneousComponent_C_mul, homogeneous_component_commutes_with_map_valuation_ring_division_transfer, complex_sign_to_zmod2, hA G₀ hG₀ m, map_mul,
      aeval_C] at key
    exact (mul_eq_zero.1 key).resolve_left (hunit ⟨s, hs⟩)

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
