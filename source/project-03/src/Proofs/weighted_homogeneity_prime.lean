module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem constant_mul_preserves_weighted_homogeneity {w : Fin 2 → ℕ} {φ : mv_poly_ring_weighted_homogeneity_frobenius_approximation p} {δ : ℕ} (c : base_ring_p p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem X0_is_prime : Prime (X 0 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (base_ring_p p))
  rw [← finSuccEquiv_X_zero (R := base_ring_p p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (base_ring_p p) 1).toMulEquiv).mp h

theorem operator_identities_imply_coprime_vanishing (operator_identities_2 : operator_identities) : coprime_vanishing := by
  intro p _ a b x ha hb _ ab_lt_p hx
  haveI : DecompositionMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
  have h_derivative_bound_4 : (b : base_ring_p p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (base_ring_p p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have h_x_ne_zero_2 : ((x 0 : ℤ) : base_ring_p p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (base_ring_p p) p]
    exact fun h => hx (h.mul_right (x 1))
  have h_x1_ne_zero : ((x 1 : ℤ) : base_ring_p p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (base_ring_p p) p]
    exact fun h => hx (h.mul_left (x 0))
  have reduce_phi_mod_p_eq : reduce_phi_mod_p p (binomial_gap_polynomial a b x) =
      C (((x 1 : ℤ) : base_ring_p p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : base_ring_p p) ^ b) * X 1 ^ a := by
    simp [reduce_phi_mod_p, binomial_gap_polynomial]
  have hpd : pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) = C ((b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a) * X 0 ^ (b - 1) := by
    rw [reduce_phi_mod_p_eq, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a ≠ 0 := mul_ne_zero h_derivative_bound_4 (pow_ne_zero _ h_x1_ne_zero)
  have hX : ¬ (X 0 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) ∣ reduce_phi_mod_p p (binomial_gap_polynomial a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → base_ring_p p)) he
    rw [reduce_phi_mod_p_eq] at h
    simp [zero_pow hb.ne', h_x_ne_zero_2] at h
  have h_rel_prime : IsRelPrime (X 0 : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) := by
    intro d h_diff_at_zero h_is_unit_diff
    obtain ⟨e, he⟩ := h_diff_at_zero
    rcases X0_is_prime.irreducible.isUnit_or_isUnit he with hd | hu
    · exact hd
    · exact absurd (dvd_trans ⟨↑hu.unit⁻¹, by rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ h_is_unit_diff) hX
  have is_rel_prime : IsRelPrime (C ((b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (reduce_phi_mod_p p (binomial_gap_polynomial a b x)) :=
    fun d hd _ => isUnit_of_dvd_unit hd ((Ne.isUnit hc).map C)
  refine ⟨(C ((b : base_ring_p p) * ((x 1 : ℤ) : base_ring_p p) ^ a) * X 0 ^ (b - 1)) ^ p,
    C (b : base_ring_p p) * X 1 ^ p * reduce_frobenius_defect p (binomial_gap_polynomial a b x),
    -(C (b : base_ring_p p) * X 1 ^ p * pderiv 0 (reduce_phi_mod_p p (binomial_gap_polynomial a b x))), p • ((b - 1) • bounded_height_framework.diophantine_approximation_bounds_2.wt a b 0), ?_,
    (constant_mul_preserves_weighted_homogeneity _ ((isWeightedHomogeneous_X (base_ring_p p) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) 0).pow (b - 1))).pow p,
    (is_rel_prime.mul_left h_rel_prime.pow_left).pow_left, ?_⟩
  · rw [auxiliary_poly_b, hpd]
  · rw [(operator_identities_2 p a b 0 (binomial_gap_polynomial a b x)).1, ← map_neg]
    congr 1
    ring

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
