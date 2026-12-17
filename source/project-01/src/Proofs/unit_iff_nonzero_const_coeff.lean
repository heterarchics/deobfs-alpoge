import Proofs.scalar_extension_lattices

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module Polynomial

private lemma witt_vector_over_Zp.unit_implies_nonzero_constant_coeff (P : Nat.Primes) {x : witt_vector_over_Zp P} (hx : IsUnit x) :
    x.coeff 0 ≠ 0 := by
  have h := (WittVector.constantCoeff : witt_vector_over_Zp P →+* _).isUnit_map hx
  rw [WittVector.constantCoeff_apply] at h
  exact h.ne_zero

theorem witt_vector_over_Zp.ideal_membership_iff_coeff_zero (P : Nat.Primes) (x : witt_vector_over_Zp P) :
    x ∈ Ideal.span {((P : ℕ) : witt_vector_over_Zp P)} ↔ x.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply,
      WittVector.coeff_p_zero, zero_mul]
  · intro hx
    by_cases h0 : x = 0
    · rw [h0]
      exact dvd_zero _
    obtain ⟨m, b, rfl⟩ := WittVector.exists_eq_pow_p_mul' x h0
    rcases m with - | m
    · rw [pow_zero, one_mul] at hx
      exact absurd hx (witt_vector_over_Zp.unit_implies_nonzero_constant_coeff P b.isUnit)
    · rw [pow_succ, mul_comm _ ((P : ℕ) : witt_vector_over_Zp P), mul_assoc]
      exact dvd_mul_right _ _

theorem witt_vector_over_Zp.unit_iff_nonzero_constant_coeff (P : Nat.Primes) (x : witt_vector_over_Zp P) : IsUnit x ↔ x.coeff 0 ≠ 0 :=
  ⟨witt_vector_over_Zp.unit_implies_nonzero_constant_coeff P, WittVector.isUnit_of_coeff_zero_ne_zero x⟩

theorem witt_vector_over_Zp.divisible_by_all_powers_implies_zero_algebraic_number_theory_minkowski (P : Nat.Primes) (x : witt_vector_over_Zp P) (h : ∀ k : ℕ, ((P : ℕ) : witt_vector_over_Zp P) ^ k ∣ x) :
    x = 0 := by
  by_contra h0
  obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x h0
  have hp0 : ((P : ℕ) : witt_vector_over_Zp P) ≠ 0 := WittVector.p_nonzero _ _
  have hdvd : ((P : ℕ) : witt_vector_over_Zp P) ∣ (b : witt_vector_over_Zp P) := by
    have := h (m + 1)
    rw [hb, pow_succ] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hp0)).mp this
  exact (WittVector.irreducible (P : ℕ)).not_isUnit (isUnit_of_dvd_unit hdvd b.isUnit)

end bounded_height_framework_2.algebraic_number_theory_minkowski
