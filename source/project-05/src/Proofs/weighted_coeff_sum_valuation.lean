import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.derivation_interpolation_data.nonarchimedean_coefficient_bounds
open MvPolynomial

namespace weighted_coeff_sum_bounds

variable {F σ : Type} [Field F] (v : AbsoluteValue F ℝ)

def sum_natAbs_coeffs (p : MvPolynomial σ F) : ℝ := ∑ μ ∈ p.support, v (p.coeff μ)

theorem sum_nat_abs_coeffs_extend_finset (p : MvPolynomial σ F) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    sum_natAbs_coeffs v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

theorem mv_poly_weighted_coeff_sum_nonneg (p : MvPolynomial σ F) : 0 ≤ sum_natAbs_coeffs v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

theorem mv_poly_coeff_le_weighted_sum (p : MvPolynomial σ F) (γ : σ →₀ ℕ) : v (p.coeff γ) ≤ sum_natAbs_coeffs v p := by
  by_cases hγ : γ ∈ p.support
  · exact Finset.single_le_sum (f := fun μ => v (p.coeff μ)) (fun _ _ => v.nonneg _) hγ
  · rw [notMem_support_iff.mp hγ, map_zero]
    exact mv_poly_weighted_coeff_sum_nonneg v p

theorem sum_nat_abs_coefficients_add_le (p q : MvPolynomial σ F) : sum_natAbs_coeffs v (p + q) ≤ sum_natAbs_coeffs v p + sum_natAbs_coeffs v q := by
  classical
  rw [sum_nat_abs_coeffs_extend_finset v (p + q) support_add,
    sum_nat_abs_coeffs_extend_finset v p Finset.subset_union_left,
    sum_nat_abs_coeffs_extend_finset v q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact v.add_le _ _

theorem mv_poly_weighted_sum_monomial_mul (a : σ →₀ ℕ) (c : F) (q : MvPolynomial σ F) :
    sum_natAbs_coeffs v (monomial a c * q) = v c * sum_natAbs_coeffs v q := by
  classical
  have hsub : (monomial a c * q).support ⊆ q.support.image (a + ·) := by
    intro μ hμ
    rw [mem_support_iff, coeff_monomial_mul'] at hμ
    split_ifs at hμ with hle
    · refine Finset.mem_image.mpr ⟨μ - a, mem_support_iff.mpr (right_ne_zero_of_mul hμ), ?_⟩
      exact add_tsub_cancel_of_le hle
    · exact absurd rfl hμ
  rw [sum_nat_abs_coeffs_extend_finset v _ hsub, Finset.sum_image fun x _ y _ h => add_left_cancel h, sum_natAbs_coeffs,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial_mul, map_mul]

theorem mv_poly_weighted_sum_submultiplicative (p q : MvPolynomial σ F) : sum_natAbs_coeffs v (p * q) ≤ sum_natAbs_coeffs v p * sum_natAbs_coeffs v q := by
  conv_lhs => rw [p.as_sum, Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive (sum_natAbs_coeffs v) (by simp [sum_natAbs_coeffs]) (sum_nat_abs_coefficients_add_le v) _ _).trans ?_
  rw [sum_natAbs_coeffs, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun μ _ => mv_poly_weighted_sum_monomial_mul v μ _ q)

theorem mv_poly_weighted_sum_one : sum_natAbs_coeffs v (1 : MvPolynomial σ F) = 1 := by
  classical
  rw [← C_1, sum_natAbs_coeffs, support_C]
  simp

theorem mv_poly_weighted_sum_X_pow (j : σ) (k : ℕ) : sum_natAbs_coeffs v ((X j : MvPolynomial σ F) ^ k) = 1 := by
  rw [X_pow_eq_monomial, ← mul_one (monomial _ _), mv_poly_weighted_sum_monomial_mul, mv_poly_weighted_sum_one, map_one, one_mul]

theorem mv_poly_weighted_sum_pow_le_pow (p : MvPolynomial σ F) (k : ℕ) : sum_natAbs_coeffs v (p ^ k) ≤ sum_natAbs_coeffs v p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mv_poly_weighted_sum_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mv_poly_weighted_sum_submultiplicative v _ _).trans (mul_le_mul_of_nonneg_right ih (mv_poly_weighted_coeff_sum_nonneg v p))

theorem mv_poly_weighted_sum_finset_prod_le {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ F) :
    sum_natAbs_coeffs v (∏ i ∈ s, g i) ≤ ∏ i ∈ s, sum_natAbs_coeffs v (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, mv_poly_weighted_sum_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (mv_poly_weighted_sum_submultiplicative v _ _).trans (mul_le_mul_of_nonneg_left ih (mv_poly_weighted_coeff_sum_nonneg v _))

theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {r n : ℕ} (p : MvPolynomial (Fin r) F) (hp : p.totalDegree ≤ n) :
    p.support.card ≤ (n + 1) ^ r := by
  classical
  have h := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin r => Finset.range (n + 1))
    (fun μ : Fin r →₀ ℕ => (μ : Fin r → ℕ)) (fun μ hμ => ?_) (fun μ _ ν _ h => DFunLike.coe_injective h)
  · rwa [Fintype.card_piFinset_const, Finset.card_range] at h
  · refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    refine ((Finsupp.le_degree i μ).trans ?_).trans hp
    exact le_of_eq_of_le rfl (le_totalDegree hμ)

theorem mv_poly_val_bound {r n : ℕ} (p : MvPolynomial (Fin r) F) (A : ℝ) (hA : 0 ≤ A) (hp : p.totalDegree ≤ n)
    (hc : ∀ γ, v (p.coeff γ) ≤ A) : sum_natAbs_coeffs v p ≤ (n + 1) ^ r * A := by
  refine (Finset.sum_le_card_nsmul _ _ A fun μ _ => hc μ).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast mv_poly_support_card_bound_height_and_support_cardinality_bounds p hp) hA

end weighted_coeff_sum_bounds

open weighted_coeff_sum_bounds in
theorem aux_t_expression_a : weighted_coeff_sum_bounds := by
  intro F _ v r n f j A hA total_coeff_degree hc γ col
  set B : ℝ := (n + 1) ^ r * A
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])) hA
  have hsum : ∑ i, (col.1 i : ℕ) ≤ r * power_r_n r n := by
    refine (Finset.sum_le_card_nsmul _ _ (power_r_n r n) fun i _ => Nat.lt_succ_iff.mp (col.1 i).is_lt).trans ?_
    simp
  refine (mv_poly_coeff_le_weighted_sum v _ _).trans ?_
  refine (mv_poly_weighted_sum_submultiplicative v _ _).trans ?_
  rw [mv_poly_weighted_sum_X_pow, mul_one]
  refine (mv_poly_weighted_sum_finset_prod_le v _ _).trans ?_
  calc ∏ i, sum_natAbs_coeffs v (f i ^ (col.1 i : ℕ)) ≤ ∏ i, B ^ (col.1 i : ℕ) :=
        Finset.prod_le_prod₀ (fun i _ => mv_poly_weighted_coeff_sum_nonneg v _) fun i _ =>
          (mv_poly_weighted_sum_pow_le_pow v _ _).trans (pow_le_pow_left₀ (mv_poly_weighted_coeff_sum_nonneg v _)
            (mv_poly_val_bound v _ A (by linarith) (total_coeff_degree i) (hc i)) _)
    _ = B ^ ∑ i, (col.1 i : ℕ) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ (r * power_r_n r n) := pow_le_pow_right₀ hB hsum

end bounded_height_framework.derivation_interpolation_data.nonarchimedean_coefficient_bounds
