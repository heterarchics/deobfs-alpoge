module
public import Proofs.dual_basis_determinant_heights
import Proofs.valuation_height_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
open NumberField Polynomial diophantine_approximation_height_bounds

private theorem height_sum_bound_heights_valuations_kahler_3 {F ι : Type} [Field F] [NumberField F] (s : Finset ι)
    (g : ι → F) : ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le_valuation_height_bounds_5 (g a) (∑ i ∈ s, g i)]

theorem polynomial_product_height_bound_heights_valuations_kahler_3 : polynomial_product_height_bound_heights_valuations_kahler_2 := by
  intro F _ _ p p' e e' H H' hH h_apply_10 hp hp' hpc hpc_condition n
  have hpos : 0 ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') := by positivity
  by_cases hn : n ≤ e + e'
  · rw [coeff_mul]
    refine (height_sum_bound_heights_valuations_kahler_3 _ _).trans ?_
    have nonvanishing_log_representation : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have log_height_bound_2 : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2 ≤ 1 + H + H' := by
      intro x _
      linarith [ht_mul_le_valuation_height_bounds_5 (p.coeff x.1) (p'.coeff x.2), hpc x.1, hpc_condition x.2]
    have h_factorization_10 : (n : ℝ) + 1 ≤ ((e : ℝ) + e' + 2) ^ 2 := by
      have h1 : (n : ℝ) ≤ e + e' := by exact_mod_cast hn
      have h2 : (0 : ℝ) ≤ e + e' := by positivity
      nlinarith
    calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          (ht (p.coeff x.1 * p'.coeff x.2) + Real.log 2)
        ≤ ∑ _x ∈ Finset.HasAntidiagonal.antidiagonal n, (1 + H + H') := Finset.sum_le_sum log_height_bound_2
      _ = ((n : ℝ) + 1) * (1 + H + H') := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        push_cast
        ring
      _ ≤ ((e : ℝ) + e' + 2) ^ 2 * (1 + H + H') :=
        mul_le_mul_of_nonneg_right h_factorization_10 (by linarith)
  · replace hn := Nat.lt_of_not_le hn
    have total_coeff_degree : (p * p').natDegree < n :=
      lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hp hp')) hn
    rw [coeff_eq_zero_of_natDegree_lt total_coeff_degree, ht_zero_valuation_height_bounds_5]
    exact hpos

end valuation_height_bounds_3.heights_valuations_kahler
