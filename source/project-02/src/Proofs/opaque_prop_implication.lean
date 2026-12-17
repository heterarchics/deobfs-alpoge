import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



theorem opaque_prop_implication_m : valuation_ring_implication_m := by
  intro _ _ hV X _ L _ n p s
  obtain ⟨⟨φ, complex_sign_to_zmod2, hunit⟩, -, -⟩ := hV X L p
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, ha, u, hu⟩
    refine ⟨u, fun i => ((complex_sign_to_zmod2 _ _).1 (hu i)).1, ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    obtain ⟨h, hφ⟩ := (complex_sign_to_zmod2 _ _).1 (hu i)
    exact ⟨i, (hunit ⟨_, h⟩).1 (by rw [hφ]; exact hi)⟩
  · rintro ⟨u, hreg, i, hi⟩
    refine ⟨fun j => φ ⟨u * s j, hreg j⟩, fun h0 => ?_, u,
      fun j => (complex_sign_to_zmod2 _ _).2 ⟨hreg j, rfl⟩⟩
    exact (hunit ⟨_, hreg i⟩).2 hi (congrFun h0 i)
  · rintro a a' ⟨ha, u, hu⟩ ⟨ha', u', hu'⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    obtain ⟨h, hφ⟩ := (complex_sign_to_zmod2 _ _).1 (hu i)
    have hU : regular_and_invertible (p (IsLocalRing.closedPoint L)) (u * s i) :=
      (hunit ⟨_, h⟩).1 (by rw [hφ]; exact hi)
    obtain ⟨h', -⟩ := (complex_sign_to_zmod2 _ _).1 (hu' i)
    have hw : u' * s i * (u * s i)⁻¹ ∈ stalk_image_subring (p (IsLocalRing.closedPoint L)) :=
      mul_mem h' hU.2.2
    have key : ∀ j, a' j = φ ⟨_, hw⟩ * a j := by
      intro j
      obtain ⟨hj, h_ne_zero_11⟩ := (complex_sign_to_zmod2 _ _).1 (hu j)
      obtain ⟨hj', sign_to_zmod2_2⟩ := (complex_sign_to_zmod2 _ _).1 (hu' j)
      rw [← h_ne_zero_11, ← sign_to_zmod2_2, ← map_mul]
      congr 1
      apply Subtype.ext
      show u' * s j = u' * s i * (u * s i)⁻¹ * (u * s j)
      have hs : s i ≠ 0 := right_ne_zero_of_mul hU.1
      have hu0 : u ≠ 0 := left_ne_zero_of_mul hU.1
      field_simp
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha'
    have hl : φ ⟨_, hw⟩ ≠ 0 := fun h0 => hj (by rw [key j, h0, zero_mul]; rfl)
    exact ⟨Units.mk0 _ hl, funext fun j => by simp [key j]⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
