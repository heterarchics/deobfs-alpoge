module
public import Proofs.power_divisibility_squarefree

public section

noncomputable section

namespace valuation_height_bounds_4

open Finset Filter Topology

variable {n : ℕ}

private lemma fin_interval_cardinality (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma mv_poly_count_divisible_by_q_bound (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    count_divisible_by_q F q ≤ q ^ n := by
  unfold count_divisible_by_q
  rw [← fin_interval_cardinality q]
  exact card_filter_le _ _

private lemma binomial_coefficient_bound_valuation_height_bounds_5 (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) :
    density_nondivisible_by_p_k F k p ≤ 1 := by
  unfold density_nondivisible_by_p_k
  have : 0 ≤ (count_divisible_by_q F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n) := by positivity
  linarith

private lemma mv_poly_density_nondivisible_by_p_nonneg (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ density_nondivisible_by_p_k F k p := by
  unfold density_nondivisible_by_p_k
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (count_divisible_by_q F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := mv_poly_count_divisible_by_q_bound F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma mv_poly_product_density_nonneg (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ product_density_up_to_z F k z :=
  prod_nonneg fun _ hp => mv_poly_density_nondivisible_by_p_nonneg F k (mem_filter.1 hp).2

private lemma mv_polynomial_bound_decreasing_in_z (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    product_density_up_to_z F k (z + 1) ≤ product_density_up_to_z F k z := by
  unfold product_density_up_to_z
  rw [range_add_one (n := z + 1), filter_insert]
  split_ifs with h
  · rw [prod_insert (fun hm => by simp at hm)]
    exact mul_le_of_le_one_left (mv_poly_product_density_nonneg F k z)
      (binomial_coefficient_bound_valuation_height_bounds_5 F k _)
  · exact le_rfl

theorem polynomial_density_convergence_main : polynomial_density_convergence := by
  intro n F k
  exact tendsto_atTop_ciInf (antitone_nat_of_succ_le (mv_polynomial_bound_decreasing_in_z F k))
    ⟨0, by rintro _ ⟨z, rfl⟩; exact mv_poly_product_density_nonneg F k z⟩

end valuation_height_bounds_4
