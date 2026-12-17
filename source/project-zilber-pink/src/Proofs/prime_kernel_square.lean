import Proofs.unit_iff_nonzero_const_coeff

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
theorem prime_not_in_kernel_square (P : Nat.Primes) (τ : 𝓞 𝔽 →+* witt_vector_over_Zp P) :
    ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩) ^ 2 := by
  intro hP
  have is_unit_preserved_under_ring_map : (RingHom.ker (Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩)).map τ ≤ Ideal.span {((P : ℕ) : witt_vector_over_Zp P)} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, witt_vector_over_Zp.ideal_membership_iff_coeff_zero]
    exact RingHom.mem_ker.mp hx
  have hsq : τ ((P : ℕ) : 𝓞 𝔽) ∈ Ideal.span {((P : ℕ) : witt_vector_over_Zp P)} ^ 2 := by
    have h := Ideal.mem_map_of_mem τ hP
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono is_unit_preserved_under_ring_map 2 h
  rw [map_natCast, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨w, hw⟩ := hsq
  have hz : ((P : ℕ) : witt_vector_over_Zp P).coeff 0 = 0 :=
    (witt_vector_over_Zp.ideal_membership_iff_coeff_zero P _).mp (Ideal.mem_span_singleton_self _)
  have kernel_nonzero : ((P : ℕ) : witt_vector_over_Zp P) ≠ 0 :=
    WittVector.p_nonzero (P : ℕ) _
  have house_one_le_one_house_function_and_theta_polynomials : ((P : ℕ) : witt_vector_over_Zp P) * w = 1 := by
    refine (mul_left_cancel₀ kernel_nonzero ?_).symm
    rw [mul_one, ← mul_assoc, ← sq]
    exact hw
  exact (witt_vector_over_Zp.unit_iff_nonzero_constant_coeff P _).mp (IsUnit.of_mul_eq_one _ house_one_le_one_house_function_and_theta_polynomials) hz

end bounded_height_framework.algebraic_number_theory_minkowski
