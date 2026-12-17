module
public import Proofs.polynomial_height_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data

open MvPolynomial

namespace height_bind_from_mul

theorem norm_of_zero_polynomial_norm_inequalities {σ : Type} : polynomial_coefficient_norm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [polynomial_coefficient_norm]

theorem norm_of_constant {σ : Type} (c : ℤ) : polynomial_coefficient_norm (C c : MvPolynomial σ ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc
    simp [polynomial_coefficient_norm]
  · unfold polynomial_coefficient_norm
    classical
    rw [support_C, ite_eq_right hc, Finset.sum_singleton, coeff_C, ite_eq_left rfl]

theorem sum_le_algebraic_independence_bounding (hA : mv_polynomial_weight_subadditive) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : polynomial_coefficient_norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polynomial_coefficient_norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_of_zero_polynomial_norm_inequalities]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hA _ _).trans (Nat.add_le_add_left ih _)

theorem weight_pow_le (hM : coefficient_nat_abs_sum_bounds) {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    polynomial_coefficient_norm (P ^ n) ≤ polynomial_coefficient_norm P ^ n := by
  induction n with
  | zero => simpa using (norm_of_constant (σ := σ) 1).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (hM _ _).trans (Nat.mul_le_mul_right _ ih)

theorem maxCoeff_finset_prod_le (hM : coefficient_nat_abs_sum_bounds) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : polynomial_coefficient_norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polynomial_coefficient_norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (norm_of_constant (σ := σ) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hM _ _).trans (Nat.mul_le_mul_left _ ih)

theorem norm_bind_monomial_bound (hM : coefficient_nat_abs_sum_bounds) {σ τ : Type}
    (f : σ → MvPolynomial τ ℤ) (L : ℕ) (hL : 1 ≤ L) (hf : ∀ v, polynomial_coefficient_norm (f v) ≤ L)
    (m : σ →₀ ℕ) (c : ℤ) (D : ℕ) (hD : (∑ v ∈ m.support, m v) ≤ D) :
    polynomial_coefficient_norm (bind₁ f (monomial m c)) ≤ c.natAbs * L ^ D := by
  rw [bind₁_monomial]
  refine (hM _ _).trans ?_
  rw [norm_of_constant]
  refine Nat.mul_le_mul_left _ ?_
  refine (maxCoeff_finset_prod_le hM _ _).trans ?_
  calc ∏ v ∈ m.support, polynomial_coefficient_norm (f v ^ m v)
      ≤ ∏ v ∈ m.support, L ^ m v :=
        Finset.prod_le_prod fun v _ => (weight_pow_le hM _ _).trans (Nat.pow_le_pow_left (hf v) _)
    _ = L ^ (∑ v ∈ m.support, m v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ D := Nat.pow_le_pow_right hL hD

end height_bind_from_mul

open height_bind_from_mul in
theorem main_implication_chain_polynomial_height_multiplicativity : mv_polynomial_weight_subadditive → coefficient_nat_abs_sum_bounds → height_bind_one_bound := by
  intro hA hM σ τ G f L hL hf
  conv_lhs => rw [G.as_sum, map_sum]
  refine (sum_le_algebraic_independence_bounding hA _ _).trans ?_
  unfold polynomial_coefficient_norm
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm =>
    norm_bind_monomial_bound hM f L hL hf m _ _ (le_totalDegree hm)

end bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data
