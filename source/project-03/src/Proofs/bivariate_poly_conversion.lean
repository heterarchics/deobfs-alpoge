module

public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open Polynomial valuation_height_bounds_3.heights_valuations_kahler

variable {K : Type} [Field K]

private def mv_to_bivariate (P : MvPolynomial (Fin 2) ℤ) : K[X][X] :=
  ∑ μ ∈ P.support, monomial (μ 1) (monomial (μ 0) (P.coeff μ : K))

private lemma mv_to_bivariate_equiv_symm (P : MvPolynomial (Fin 2) ℤ) :
    mv_to_bivariate P = (Bivariate.equivMvPolynomial K).symm (P.map (Int.castRingHom K)) := by
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.monomial_eq, Finsupp.prod_pow, Fin.prod_univ_two,
    map_mul, map_mul, map_pow, map_pow, Bivariate.equivMvPolynomial_symm_C,
    Bivariate.equivMvPolynomial_symm_X_0, Bivariate.equivMvPolynomial_symm_X_1, ← mul_assoc,
    ← C_pow, ← C_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, eq_intCast]

private lemma mv_to_bivariate_ne_zero [CharZero K] {P : MvPolynomial (Fin 2) ℤ} (hP : P ≠ 0) :
    (mv_to_bivariate P : K[X][X]) ≠ 0 := by
  rw [mv_to_bivariate_equiv_symm, Ne, map_eq_zero_iff _ (AlgEquiv.injective _)]
  exact fun h ↦ hP (MvPolynomial.map_injective _ (RingHom.injective_int _) (by simpa using h))

private lemma mv_to_bivariate_eval (P : MvPolynomial (Fin 2) ℤ) (x y : K) :
    (mv_to_bivariate P).evalEval x y = MvPolynomial.aeval ![x, y] P := by
  have h : (aevalAeval x y).comp (Bivariate.equivMvPolynomial K).symm.toAlgHom =
      MvPolynomial.aeval ![x, y] := by
    ext i
    fin_cases i <;> simp [Bivariate.equivMvPolynomial_symm_X_0,
      Bivariate.equivMvPolynomial_symm_X_1]
  rw [mv_to_bivariate_equiv_symm, ← coe_aevalAeval_eq_evalEval, ← algebraMap_int_eq,
    ← MvPolynomial.aeval_map_algebraMap K ![x, y] P, ← h]
  rfl

private lemma mv_poly_degree_bound_implies_height_bound {P : MvPolynomial (Fin 2) ℤ} {n : ℕ}
    (hP : ∀ i, P.degreeOf i ≤ n) : bounded_bivariate_polynomial (mv_to_bivariate P : K[X][X]) n := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun μ hμ ↦ ?_, fun j ↦ ?_⟩
  · exact (natDegree_monomial_le _).trans ((MvPolynomial.monomial_le_degreeOf 1 hμ).trans (hP 1))
  · rw [mv_to_bivariate, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun μ hμ ↦ ?_
    rw [coeff_monomial]
    split_ifs
    · exact (natDegree_monomial_le _).trans
        ((MvPolynomial.monomial_le_degreeOf 0 hμ).trans (hP 0))
    · simp

theorem integer_to_bivariate_lift_instance : integer_to_bivariate_lift := fun _ _ _ P _ hP total_coeff_degree ↦
  ⟨mv_to_bivariate P, mv_to_bivariate_ne_zero hP, mv_poly_degree_bound_implies_height_bound total_coeff_degree, mv_to_bivariate_eval P⟩

end valuation_height_bounds_3.quadratic_field_height_bounds
