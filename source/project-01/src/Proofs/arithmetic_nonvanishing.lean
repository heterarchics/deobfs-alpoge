module
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

private lemma algebra_map_generator_nonzero (hθ : nonvanishing_of_period_matrix_gaussian_theta_transformations_2) {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) {L : Type} [Field L] {i : L →+* ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}
    (hρ : kernel_equals_evaluation_ideal L i τ M F ρ) (d : derivation_rank_kernel_structure g M) : ρ (X d) ≠ 0 := by
  intro h
  have hmem : X d ∈ extended_vanishing_ideal L i τ M := hρ ▸ RingHom.mem_ker.mpr h
  obtain ⟨z, hz⟩ := hθ g M τ hτ d
  have house_zero_eq_zero_house_function_and_theta_polynomials := RingHom.mem_ker.mp hmem
  rw [eval₂Hom_X'] at house_zero_eq_zero_house_function_and_theta_polynomials
  exact hz (congrFun house_zero_eq_zero_house_function_and_theta_polynomials z)

theorem lattice_implies_arithmetic_nonvanishing_gaussian_theta_transformations_2 : lattice_implies_arithmetic_nonvanishing_gaussian_theta_transformations_3 := by
  intro hθ g M hM τ hτ L _ i F _ _ ρ hρ c h
  have complex_sign_to_zmod2 := congrArg Subtype.val h
  change ρ (X c) / ρ (X (zero_cocycle hM)) = 0 at complex_sign_to_zmod2
  rcases div_eq_zero_iff.mp complex_sign_to_zmod2 with hc | h0
  · exact algebra_map_generator_nonzero hθ hτ hρ c hc
  · exact algebra_map_generator_nonzero hθ hτ hρ _ h0

end bounded_height_framework_2.gaussian_theta_transformations
