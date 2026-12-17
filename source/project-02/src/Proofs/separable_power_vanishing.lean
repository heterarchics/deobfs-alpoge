import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

theorem separable_power_condition : finite_place_integrality := by
  intro Λ _ G N hsep
  classical
  set I : Ideal Λ[X] := Ideal.span {G, derivative G} with hI
  suffices h : C N ∈ I.radical by
    obtain ⟨e, he⟩ := h
    exact ⟨e, by simpa [kernel_vanishing_condition, map_pow] using he⟩
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro Q ⟨hIQ, hQ⟩
  by_contra hN
  let K := FractionRing (Λ[X] ⧸ Q)
  let ψ : Λ[X] →+* K := (algebraMap (Λ[X] ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  let ρ : Λ →+* K := ψ.comp C
  have hψ : ∀ p : Λ[X], (p.map ρ).eval (ψ X) = ψ p := by
    intro p
    rw [eval_map]
    have : eval₂RingHom ρ (ψ X) = ψ := by
      ext a <;> simp [ρ]
    exact congrArg (fun f : Λ[X] →+* K => f p) this
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ p ∈ I, ψ p = 0 := by
    intro p hp
    simp [ψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hIQ hp)]
  have h_rho_le_wide_d : ρ N ≠ 0 := by
    intro h0
    apply hN
    have h1 : algebraMap (Λ[X] ⧸ Q) K (Ideal.Quotient.mk Q (C N)) = 0 := h0
    rw [← map_zero (algebraMap (Λ[X] ⧸ Q) K)] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective _ K h1)
  obtain ⟨a, b, hab⟩ := hsep K ρ h_rho_le_wide_d
  have h := congrArg (eval (ψ X)) hab
  rw [derivative_map] at h
  simp only [eval_add, eval_mul, eval_one, hψ] at h
  rw [house_zero_eq_zero_house_function_and_theta_polynomials G (Ideal.subset_span (by simp)),
    house_zero_eq_zero_house_function_and_theta_polynomials (derivative G) (Ideal.subset_span (by simp))] at h
  simp at h

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
