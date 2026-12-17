import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace kaehler_differential_basic

theorem kaehler_differential_smul_height_kahler_differential_bounds {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) (a : K)
    (ω : Ω[K⁄F]) : omega_tprod F m (a • ω) = a ^ m • omega_tprod F m ω := by
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => Ω[K⁄F])).map_smul_univ
    (fun _ => a) (fun _ => ω)
  simpa [Finset.prod_const, omega_tprod] using h

theorem kaehler_differential_zero {F K : Type} [Field F] [Field K] [Algebra F K] (m : ℕ) :
    omega_tprod F (m + 1) (0 : Ω[K⁄F]) = 0 :=
  (PiTensorProduct.tprod K (s := fun _ : Fin (m + 1) => Ω[K⁄F])).map_coord_zero 0 rfl

end kaehler_differential_basic

theorem kaehler_differential_basic : base_hypothesis_implies_conclusion_f := by
  intro _ F K _ _ _ _ _ v m M N τ s H _ hW W frame_derivative_formula
  obtain ⟨⟨u, d, g⟩, hc, hf⟩ := hW W frame_derivative_formula
  obtain ⟨hD, hd, -, -, -⟩ := hc
  simp only at hD hd hf
  refine ⟨(N : K) * (s * (u / d) ^ m), hf.2.1, u, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have h0 : KaehlerDifferential.D F K τ = 0 := by
      rw [map_zero, eq_comm, smul_eq_zero] at hD
      exact hD.resolve_left hd
    rcases m with _ | m
    · simp [h0]
    · simp [h0, kaehler_differential_basic.kaehler_differential_zero]
  · rw [hD, smul_smul, kaehler_differential_basic.kaehler_differential_smul_height_kahler_differential_bounds, smul_smul, mul_assoc (N : K), mul_assoc s,
      ← mul_pow, show u / d * (u⁻¹ * d) = 1 by field_simp, one_pow, mul_one]

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
