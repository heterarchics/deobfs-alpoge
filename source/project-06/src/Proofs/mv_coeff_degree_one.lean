import Proofs.dual_basis_norm_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField MvPolynomial

private theorem mv_coeff_degree_one_mul {σ R : Type*} [CommRing R] {μ : σ →₀ ℕ}
    (hμ : μ.degree = 1) (p q : MvPolynomial σ R) :
    (p * q).coeff μ = p.coeff 0 * q.coeff μ + p.coeff μ * q.coeff 0 := by
  classical
  have h0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hanti : Finset.HasAntidiagonal.antidiagonal μ = {(0, μ), (μ, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      rw [map_add] at hμ
      rcases (by omega : a.degree = 0 ∨ b.degree = 0) with h | h
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair (by simp [Ne.symm h0])]

private theorem constant_coeff_aeval_substitution {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem alias_of_mv_coeff_degree_one : polynomial_relation_property_algebraic_number_theory_minkowski := by
  intro F _ _ r n s i t ω L δ hω hL hδ μ hμ
  have valuation_subring_integral_2 : ∀ P : MvPolynomial (Fin r) ℤ, (polynomial_evaluation_shift s P).coeff 0 = aeval s P := fun P => by
    exact constant_coeff_aeval_substitution s P
  have h_nonneg_expression : ∀ j, aeval s (X i * ω j - ∑ k, C (t j k) * ω k) = 0 := fun j => by
    simp [hω j]
  have hsum : polynomial_evaluation_shift s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j) =
      ∑ j, polynomial_evaluation_shift s (X i * ω j - ∑ k, C (t j k) * ω k) * polynomial_evaluation_shift s (L j) := by
    simp only [polynomial_evaluation_shift, map_sum, map_mul]
  rw [hsum]
  rcases (by omega : μ.degree = 0 ∨ μ.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    simp only [← constantCoeff_eq, map_sum, map_mul, constantCoeff_X, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [constantCoeff_eq, valuation_subring_integral_2, h_nonneg_expression, zero_mul]
  · simp only [coeff_sum, mv_coeff_degree_one_mul h, valuation_subring_integral_2, h_nonneg_expression, zero_mul, zero_add]
    have hμ0 : (0 : Fin r →₀ ℕ) ≠ μ := by rintro rfl; simp at h
    have h_linear_map_3 : ∀ j, (polynomial_evaluation_shift s (X i * ω j - ∑ k, C (t j k) * ω k)).coeff μ =
        (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
          s i * (polynomial_evaluation_shift s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ := by
      intro j
      have e : polynomial_evaluation_shift s (X i * ω j - ∑ k, C (t j k) * ω k) =
          (C (s i) + X i) * polynomial_evaluation_shift s (ω j) - ∑ k, C (t j k : 𝓞 F) * polynomial_evaluation_shift s (ω k) := by
        simp [polynomial_evaluation_shift]
      rw [e, coeff_sub, mv_coeff_degree_one_mul h, coeff_sum]
      simp only [coeff_C_mul]
      simp [coeff_C, coeff_X, hμ0, valuation_subring_integral_2]
      ring
    have hr : (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff 0 *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff μ +
        (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff μ *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff 0 =
        if Finsupp.single i 1 = μ then δ else 0 := by
      simp [coeff_C, coeff_X, hμ0]
    have key : ∑ j, (s i * (polynomial_evaluation_shift s (ω j)).coeff μ -
        ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ) * aeval s (L j) = 0 := by
      have e : ∀ j, (s i * (polynomial_evaluation_shift s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ) * aeval s (L j) =
          (∑ k, (t k j : 𝓞 F) * aeval s (L k)) * (polynomial_evaluation_shift s (ω j)).coeff μ -
            ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ * aeval s (L j) := by
        intro j
        rw [← hL j]
        simp only [sub_mul, Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, sub_eq_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hsplit : ∀ j, ((if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
        s i * (polynomial_evaluation_shift s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ) *
          aeval s (L j) = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) * aeval s (L j) +
        (s i * (polynomial_evaluation_shift s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ) * aeval s (L j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => by rw [h_linear_map_3 j, hsplit j], Finset.sum_add_distrib, key,
      add_zero, hr]
    by_cases hi : Finsupp.single i 1 = μ <;> simp [hi, hδ]

theorem alias_of_mv_coeff_degree_one_2 : polynomial_relation_property_algebraic_number_theory_minkowski := alias_of_mv_coeff_degree_one

end bounded_height_framework.algebraic_number_theory_minkowski
