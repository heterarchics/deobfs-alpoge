module
public import Proofs.wronskian_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.relation_1_preserves_property
open bounded_height_framework.distance_completeness bounded_height_framework.V.extended_scheme_height_properties

theorem exterior_power_kahler_differential_uniqueness (hFE : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) {k K : Type} [Field k]
    [NumberField k] [Field K] [Algebra k K] [CharZero K] {n : ℕ} (hrank : Module.rank K Ω[K⁄k] = n)
    (shift_deriv : Module.Basis (Fin n) K (Derivation ℚ K K)) {τ y : Fin n → K}
    (homogeneous_poly_deriv_at_zero : ∀ a b, shift_deriv b (τ a) = if a = b then 1 else 0) {a φ c : K}
    (h : a • φ • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (τ i)) =
      c • exteriorPower.ιMulti K n (fun i => KaehlerDifferential.D k K (y i))) :
    a * φ = c * wronskian_determinant_valuation_wronskian_derivation_main (fun j => shift_deriv j) y := by
  obtain ⟨E, hE, -⟩ := hFE k K n hrank shift_deriv
  have hτ : (Matrix.of fun i j => shift_deriv j (τ i)).det = 1 := by
    have house_one_le_one_house_function_and_theta_polynomials : (Matrix.of fun i j => shift_deriv j (τ i)) = 1 := by
      ext i j
      simp [homogeneous_poly_deriv_at_zero, Matrix.one_apply]
    rw [house_one_le_one_house_function_and_theta_polynomials, Matrix.det_one]
  have h_k_exists := congrArg E h
  simp only [map_smul, smul_eq_mul] at h_k_exists
  rw [hE τ, hE y, hτ, mul_one] at h_k_exists
  simpa [wronskian_determinant_valuation_wronskian_derivation_main, mul_assoc] using h_k_exists

end bounded_height_framework.distance_completeness.relation_1_preserves_property
