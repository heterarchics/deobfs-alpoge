import Proofs.scaled_space_membership

noncomputable section

namespace multivariate_polynomial_homogeneous.substitution_coefficient_estimates

open MvPolynomial valuation_weight_filtration

variable (p : ℕ)

section Twist

variable {R : Type} [CommRing R] {s m : ℕ}

private theorem prod_power_rewrite (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) =
      ∏ i, ξ i ^ Finsupp.weight (number_field_height_closure.modified_weight p i) b := by
  classical
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [number_field_height_closure.modified_weight, Ne.symm hi]) (by simp)]
  simp [number_field_height_closure.modified_weight, ← pow_mul, mul_comm]

private theorem aeval_monomial_transformed (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (number_field_height_closure.modified_weight p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc, ← prod_power_rewrite]
  simp only [mul_pow, Finsupp.prod, map_prod, map_pow, Finset.prod_mul_distrib]

private theorem aeval_coeff_formula_substitution_coefficient_estimates (ξ : Fin s → R) (Q : number_field_height_closure.mv_polynomial_indexed R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (number_field_height_closure.modified_weight p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, coeff_sum, aeval_monomial_transformed, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, zero_mul]

private theorem eval2_aeval_identity {A : Type} [CommRing A] (ξ index_map_x : Fin s → R)
    (hξ : ∀ i, ξ i * index_map_x i = 1) (f : R →+* A) (x : Fin s × Fin m → A)
    (Q : number_field_height_closure.mv_polynomial_indexed R s m) :
    eval₂ f (fun v => x v * f (index_map_x v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) =
      eval₂ f x Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, aeval_X, eval₂_mul, hP, eval₂_mul, eval₂_C, eval₂_X, mul_left_comm (f _), map_pow,
      ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one, eval₂_mul, eval₂_X]

private theorem inverse_product_in_filter_space {K : Type} [Field K] [Algebra K R] {H : ℕ}
    (Φ : number_field_height_closure.filtered_ring K R s H) {ξ index_map_x : R} (hξ : ξ * index_map_x = 1) (h₁ : ξ ∈ Φ.space 1) (h₂ :
        index_map_x ∈ Φ.space 1)
    {N d e : ℕ} (hle : d ≤ N + e) (independent_on_Z : N ≤ d + e) : index_map_x ^ N * ξ ^ d ∈ Φ.space e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm index_map_x, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (power_in_scaled_space Φ h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_right_comm, ← mul_pow, mul_comm index_map_x, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (power_in_scaled_space Φ h₂ k)

end Twist

variable [Fact p.Prime]

def scaled_aeval_polynomial {R : Type} [CommRing R] {s m : ℕ} (ξ index_map_x : Fin s → R) (N : ℕ)
    (Q : number_field_height_closure.mv_polynomial_indexed R s m) : number_field_height_closure.mv_polynomial_indexed R s m :=
  C ((∏ i, index_map_x i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

omit [Fact p.Prime] in
private theorem scaled_aeval_coeff_formula {R : Type} [CommRing R] {s m : ℕ} (ξ index_map_x : Fin s → R) (N : ℕ)
    (Q : number_field_height_closure.mv_polynomial_indexed R s m) (b : Fin s × Fin m →₀ ℕ) :
    (scaled_aeval_polynomial p ξ index_map_x N Q).coeff b =
      (∏ i, index_map_x i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (number_field_height_closure.modified_weight p i) b) := by
  rw [scaled_aeval_polynomial, coeff_C_mul, aeval_coeff_formula_substitution_coefficient_estimates]

variable {p} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem main_substitution_estimate {s H m l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : number_field_height_closure.filtered_ring K R s H) (ξ index_map_x : Fin s → R) (Q : number_field_height_closure.mv_polynomial_indexed R s m)
    (hξ : ∀ i, ξ i * index_map_x i = 1 ∧ ξ i ∈ Φ.space 1 ∧ index_map_x i ∈ Φ.space 1)
    (h_approx_cond : ∀ b ∈ Q.support, weight_condition_substitution_coefficient_estimates p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    mv_polynomial_weight_bounded (number_field_height_closure.secondary_exponent p) w₀ (scaled_aeval_polynomial p ξ index_map_x (l * p ^ m) Q) ∧
      (∀ b, (scaled_aeval_polynomial p ξ index_map_x (l * p ^ m) Q).coeff b ∈ Φ.space (D + s * c * p ^ m)) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
        f (∏ i, ξ i) ^ (l * p ^ m) *
          eval₂ f (fun v => x v * f (index_map_x v.1) ^ p ^ ((v.2 : ℕ) + 1))
            (scaled_aeval_polynomial p ξ index_map_x (l * p ^ m) Q) := by
  refine ⟨fun b hb => ?_, fun b => ?_, fun A _ f x => ?_⟩
  · rw [mem_support_iff, scaled_aeval_coeff_formula] at hb
    exact (h_approx_cond b (mem_support_iff.mpr fun h => hb (by rw [h, zero_mul, mul_zero]))).2.1
  · rw [scaled_aeval_coeff_formula]
    by_cases hb : b ∈ Q.support
    · rw [← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
      refine Φ.mono (le_of_eq (by simp [mul_assoc])) (Φ.mul_mem (hD b)
        (prod_mem_space_of_mem_space Φ Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      have hi := abs_le.mp ((h_approx_cond b hb).1 i)
      exact inverse_product_in_filter_space Φ (hξ i).1 (hξ i).2.1 (hξ i).2.2 (by zify; linarith)
        (by zify; linarith)
    · rw [notMem_support_iff.mp hb, zero_mul, mul_zero]
      exact (Φ.space _).zero_mem
  · rw [scaled_aeval_polynomial, eval₂_mul, eval₂_C, eval2_aeval_identity p ξ index_map_x (fun i => (hξ i).1), ← mul_assoc,
      map_pow, ← mul_pow, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => (hξ i).1, map_one, one_pow, one_mul]

end multivariate_polynomial_homogeneous.substitution_coefficient_estimates
