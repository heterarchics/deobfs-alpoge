module
public import Proofs.diophantine_approx_bound_2
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def pair_index_equiv (M : ℕ) : Fin 2 × Fin (M + 1) × Fin (M + 1) ≃ Fin (2 * (M + 1) ^ 2) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

def pair_key_from_index (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) : P.K :=
  ((((pair_index_equiv P.M).symm l).1 : ℕ) : P.K) +
    P.x ((pair_index_equiv P.M).symm l).2.2 / P.x ((pair_index_equiv P.M).symm l).2.1

private theorem mv_poly_coeff_sum_subadditive {σ : Type} (p q : MvPolynomial σ ℤ) :
    ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (p + q).support, ((p + q).coeff a).natAbs
      ≤ ∑ a ∈ p.support ∪ q.support, ((p + q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ p.support ∪ q.support, ((p.coeff a).natAbs + (q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (p.coeff a) (q.coeff a)
    _ = ∑ a ∈ p.support, (p.coeff a).natAbs + ∑ a ∈ q.support, (q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ h => by
            rw [notMem_support_iff.mp h, Int.natAbs_zero]]

private theorem nat_abs_coeff_sum_variable {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  simp [support_X]

private theorem poly_variable_degree_bound {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    main_estimates_and_descent g (X i : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_X]; exact hg, by rw [nat_abs_coeff_sum_variable]; exact Nat.one_le_two_pow⟩

private theorem sum_of_vars {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i j : σ) :
    main_estimates_and_descent g (X i + X j : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans ?_, (mv_poly_coeff_sum_subadditive _ _).trans ?_⟩
  · rw [totalDegree_X, totalDegree_X, max_self]; exact hg
  · rw [nat_abs_coeff_sum_variable, nat_abs_coeff_sum_variable]
    calc 1 + 1 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg

theorem pair_ratio_case_zero (P : Pair) (b i : Fin (P.M + 1)) :
    pair_key_from_index P (pair_index_equiv P.M (0, b, i)) = P.x i / P.x b := by
  simp [pair_key_from_index]

theorem pair_ratio_case_one (P : Pair) (b i : Fin (P.M + 1)) :
    pair_key_from_index P (pair_index_equiv P.M (1, b, i)) = 1 + P.x i / P.x b := by
  simp [pair_key_from_index]

theorem pair_index_satisfies_property (P : Pair) (l : Fin (2 * (P.M + 1) ^ 2)) :
    bounded_rational_expression (2 * (P.M + 1) ^ 2) P.x (pair_key_from_index P l) := by
  have hg : 1 ≤ 2 * (P.M + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  obtain ⟨⟨e, b, i⟩, rfl⟩ := (pair_index_equiv P.M).surjective l
  have hb : aeval P.x (X b : MvPolynomial (Fin (P.M + 1)) ℤ) ≠ 0 := by rw [aeval_X]; exact P.x_ne b
  rcases (by fin_cases e <;> simp : e = 0 ∨ e = 1) with rfl | rfl
  · refine ⟨X i, X b, poly_variable_degree_bound hg i, poly_variable_degree_bound hg b, hb, ?_⟩
    rw [pair_ratio_case_zero, aeval_X, aeval_X, mul_div_cancel₀ _ (P.x_ne b)]
  · refine ⟨X b + X i, X b, sum_of_vars hg b i, poly_variable_degree_bound hg b, hb, ?_⟩
    rw [pair_ratio_case_one, map_add, aeval_X, aeval_X, mul_add, mul_one, mul_div_cancel₀ _ (P.x_ne b)]

end bounded_height_framework.height_bound_counting_lift.resultant_valuation_derivations
