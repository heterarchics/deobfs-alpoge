import Proofs.adjugate_height_bound_2

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound

open MvPolynomial

namespace coeff_matrix_cramer_prop

theorem mem_degree_set {q D : ℕ} (ν : Fin q →₀ ℕ) (h : ν.degree = D) : ν ∈ antidiagonal_finsupp q D := by
  refine Finset.mem_map.2 ⟨⇑ν, Finset.Nat.mem_antidiagonalTuple.2 ?_, ?_⟩
  · rw [← h, Finsupp.degree_eq_sum]
  · ext i
    rfl

end coeff_matrix_cramer_prop

theorem cramer_matrix_coefficient_identity : coeff_matrix_cramer_prop := by
  intro F _ q D β e if_then_pick he g hg
  set M : Matrix (antidiagonal_finsupp q D) (antidiagonal_finsupp q D) F := Matrix.of fun μ ν => (e (if_then_pick μ)).coeff ν with hM
  set r : antidiagonal_finsupp q D → F := fun ν => g.coeff ν with hr
  ext ν
  rw [coeff_C_mul, coeff_sum]
  simp only [coeff_C_mul]
  by_cases hν : ν.degree = D
  · have key := congrFun (Matrix.vecMul_vecMul r M.adjugate M) ⟨ν, coeff_matrix_cramer_prop.mem_degree_set ν hν⟩
    rw [Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one] at key
    simpa [Matrix.vecMul, dotProduct, hM, hr] using key.symm
  · rw [hg.coeff_eq_zero hν, mul_zero]
    refine (Finset.sum_eq_zero fun μ _ => ?_).symm
    rw [(he (if_then_pick μ)).coeff_eq_zero hν, mul_zero]

end bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound
