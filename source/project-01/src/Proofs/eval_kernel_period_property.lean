module
public import Proofs.gaussian_theta_galois_equivariance

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

private lemma eval2_hom_comp_eq_eval2 {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P z = eval (fun c => θ c z) (P.map f) := by
  rw [eval_map, coe_eval₂Hom]
  exact MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P

private lemma kernel_membership_iff_vanishing_gaussian_theta_transformations {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) :
    P ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ) ↔
      ∀ z, eval (fun c => θ c z) (P.map f) = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  simp only [eval2_hom_comp_eq_eval2, Pi.zero_apply]

theorem conditional_period_property_implication_main : conditional_period_property_implication := by
  intro hcyc group_morphism_eq_of_hom_eq g M hM hconj τ hτ L _ _ i y hy hζ F _ _ ρ hρ s k hk homomorphism_lift_via_surjection σ hσ
  obtain ⟨φ, hφ⟩ := group_morphism_eq_of_hom_eq L i s
  obtain ⟨ζ₁, hζ₁⟩ := (hcyc M hM L i s hζ).1
  have h_root_unity_map : φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k := by
    rw [← hζ₁, hφ, homomorphism_lift_via_surjection ζ₁ hζ₁]
  obtain ⟨τ', κ', hτ', h_ideal_membership_6, hrel⟩ := hconj φ k hk h_root_unity_map σ hσ τ hτ
  obtain ⟨infinite_place_coefficient_data, h_second_component_14⟩ := hy
  have hcomp : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  refine ⟨τ', κ' * φ infinite_place_coefficient_data, hτ', ?_, ?_⟩
  · ext P
    rw [hρ, extended_vanishing_ideal, evaluation_ideal_gaussian_theta_transformations_4, kernel_membership_iff_vanishing_gaussian_theta_transformations,
      kernel_membership_iff_vanishing_gaussian_theta_transformations, hrel, map_map, hcomp]
  · rw [h_ideal_membership_6, h_second_component_14]
    funext c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ, mul_assoc]

end bounded_height_framework_2.gaussian_theta_transformations
