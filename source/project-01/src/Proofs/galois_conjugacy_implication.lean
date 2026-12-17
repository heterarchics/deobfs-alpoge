module
public import Proofs.gaussian_theta_galois_equivariance

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

private lemma constant_one_function_is_one (aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : norm_and_identity_conditions) (g M : ℕ) (hM : 0 < M) :
    (twisting_factor M 1 : derivation_rank_kernel_structure g M → ℂ) = fun _ => 1 :=
  funext ((aeval_homogeneous_scalar_mul_polynomial_kernel_quotient g M hM 1).2.2)

theorem conditional_main_implication_holds : conditional_main_implication_gaussian_theta_transformations_2 := by
  intro hcyc hbij aeval_homogeneous_scalar_mul_polynomial_kernel_quotient hrefl g M hM N₁ hC hN hB τ hτ L _ _ i y hy hζ _
  refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, RingHom.ext fun _ => rfl, ?_, ?_⟩
  · rw [Module.finrank_self]
    norm_num
  intro F _ _ ρ hρ
  have e : (algebraMap L L ∘ y) = y := funext fun _ => rfl
  rw [e]
  obtain ⟨m₀, H⟩ := hN τ hτ L i y hy hζ F ρ hρ
  refine ⟨m₀, ?_, ?_⟩
  · obtain ⟨infinite_place_coefficient_data, h_second_component_14⟩ := hy
    have house_one_le_one_house_function_and_theta_polynomials := constant_one_function_is_one aeval_homogeneous_scalar_mul_polynomial_kernel_quotient g M hM
    have existence_of_differentiable_determinant_function : RingHom.ker ρ =
        evaluation_ideal_gaussian_theta_transformations_4 L i τ M (Equiv.refl _) (twisting_factor M 1) := by
      rw [house_one_le_one_house_function_and_theta_polynomials, hrefl]
      exact hρ
    have h_ideal_membership_6 : (fun c => twisting_factor M 1 c * theta_series_zero_linear_term M τ (Equiv.refl _ c)) =
        infinite_place_coefficient_data • (i ∘ y) := by
      funext c
      rw [house_one_le_one_house_function_and_theta_polynomials, one_mul, Equiv.refl_apply, h_second_component_14]
    have h_diff_determinant := H i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
      (fun c => ((aeval_homogeneous_scalar_mul_polynomial_kernel_quotient g M hM 1).2.1 c).symm) τ infinite_place_coefficient_data hτ existence_of_differentiable_determinant_function h_ideal_membership_6
    rw [house_one_le_one_house_function_and_theta_polynomials] at h_diff_determinant
    exact hB τ hτ L i y infinite_place_coefficient_data h_second_component_14 hζ F ρ hρ m₀ h_diff_determinant
  · intro s
    obtain ⟨k, hk, homomorphism_lift_via_surjection⟩ := (hcyc M hM L i s hζ).2
    obtain ⟨σ, hσ⟩ := hbij g M hM k hk
    obtain ⟨τ', κ, hτ', existence_of_differentiable_determinant_function, h_ideal_membership_6⟩ := hC τ hτ L i y hy hζ F ρ hρ s k hk homomorphism_lift_via_surjection σ hσ
    exact ⟨τ', σ, twisting_factor M k, κ, hτ', (aeval_homogeneous_scalar_mul_polynomial_kernel_quotient g M hM k).1, existence_of_differentiable_determinant_function, h_ideal_membership_6,
      H s k hk homomorphism_lift_via_surjection σ hσ τ' κ hτ' existence_of_differentiable_determinant_function h_ideal_membership_6⟩

end bounded_height_framework_2.gaussian_theta_transformations
