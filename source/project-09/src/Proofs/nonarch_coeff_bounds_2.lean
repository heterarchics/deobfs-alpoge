import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
open MvPolynomial

namespace nonarch_coeff_bounds

variable {F : Type} [Field F] {v : AbsoluteValue F ℝ}

theorem max_coeff_sum_le (boolean_component_weight : IsNonarchimedean v) {ι : Type} (s : Finset ι) (g : ι → F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, v (g i) ≤ c) : v (∑ i ∈ s, g i) ≤ c := by
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (boolean_component_weight _ _).trans (max_le (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem nonarch_mv_poly_mul_coeff_bound (boolean_component_weight : IsNonarchimedean v) {σ : Type} {p q : MvPolynomial σ F} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hp : ∀ γ, v (p.coeff γ) ≤ a) (hq : ∀ γ, v (q.coeff γ) ≤ b) (γ : σ →₀ ℕ) :
    v ((p * q).coeff γ) ≤ a * b := by
  classical
  rw [coeff_mul]
  refine max_coeff_sum_le boolean_component_weight _ _ (mul_nonneg ha hb) fun x _ => ?_
  rw [map_mul]
  exact mul_le_mul (hp _) (hq _) (v.nonneg _) ha

theorem nonarch_mv_poly_pow_coeff_bound (boolean_component_weight : IsNonarchimedean v) {σ : Type} {p : MvPolynomial σ F} {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ γ, v (p.coeff γ) ≤ a) (k : ℕ) (γ : σ →₀ ℕ) : v ((p ^ k).coeff γ) ≤ a ^ k := by
  induction k generalizing γ with
  | zero =>
    classical
    rw [pow_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact nonarch_mv_poly_mul_coeff_bound boolean_component_weight (pow_nonneg ha k) ha ih hp γ

theorem nonarch_mv_poly_prod_pow_coeff_bound (boolean_component_weight : IsNonarchimedean v) {σ ι : Type} (f : ι → MvPolynomial σ F) (α : ι → ℕ) {A : ℝ}
    (hA : 0 ≤ A) (hf : ∀ i γ, v ((f i).coeff γ) ≤ A) (s : Finset ι) (γ : σ →₀ ℕ) :
    v ((∏ i ∈ s, f i ^ α i).coeff γ) ≤ A ^ (∑ i ∈ s, α i) := by
  induction s using Finset.cons_induction generalizing γ with
  | empty =>
    classical
    rw [Finset.prod_empty, Finset.sum_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, pow_add]
    exact nonarch_mv_poly_mul_coeff_bound boolean_component_weight (pow_nonneg hA _) (pow_nonneg hA _) (nonarch_mv_poly_pow_coeff_bound boolean_component_weight hA (hf a) (α a)) ih γ

theorem nonarch_X_coeff_bound {σ : Type} (j : σ) (γ : σ →₀ ℕ) : v ((X j : MvPolynomial σ F).coeff γ) ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

end nonarch_coeff_bounds

open nonarch_coeff_bounds in
theorem coeff_bound_nonarchimedean_main : nonarch_coeff_bounds := by
  intro F _ v r n f j A boolean_component_weight hA hf γ col
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := zero_le_one.trans hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * power_r_n r n := by
    calc ∑ i, (col.1 i : ℕ) ≤ ∑ _i : Fin r, power_r_n r n :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (col.1 i).isLt
      _ = r * power_r_n r n := by simp
  have hentry := nonarch_mv_poly_mul_coeff_bound boolean_component_weight (pow_nonneg h_poly_coeff_nonneg _) (pow_nonneg zero_le_one _)
    (nonarch_mv_poly_prod_pow_coeff_bound boolean_component_weight f (fun i => (col.1 i : ℕ)) h_poly_coeff_nonneg hf Finset.univ)
    (nonarch_mv_poly_pow_coeff_bound boolean_component_weight zero_le_one (nonarch_X_coeff_bound j) (col.2 : ℕ))
    (Finsupp.equivFunOnFinite.symm fun i => (γ i : ℕ))
  rw [one_pow, mul_one] at hentry
  exact hentry.trans (pow_le_pow_right₀ hA hsum)

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
