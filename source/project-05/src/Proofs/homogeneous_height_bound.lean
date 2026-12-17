module

public import Proofs.orbit_prime_divisors

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open MvPolynomial rigid_pair height_bound_framework

variable {F : Type} [Field F]

private theorem natDegree_bounded_by_totalDegree_algebraic_height_bounds_2 (P : MvPolynomial (Fin 2) F) :
    (specialized_aeval P).natDegree ≤ P.totalDegree := by
  rw [dehomogenize_expansion]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  simp [Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem coeff_of_homogeneous_univariate {n : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : P.IsHomogeneous n) (k : ℕ) :
    (specialized_aeval P).coeff k = 0 ∨ ∃ m, (specialized_aeval P).coeff k = P.coeff m := by
  rw [dehomogenize_expansion, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : ∃ m ∈ P.support, m 0 = k
  · obtain ⟨m, hm, rfl⟩ := h
    refine Or.inr ⟨m, ?_⟩
    rw [Finset.sum_eq_single m (fun m' hm' kernel_nonzero => ite_eq_right fun h0 => kernel_nonzero ?_) (absurd hm),
      ite_eq_left rfl]
    have h1 := hP (mem_support_iff.mp hm)
    have h2 := hP (mem_support_iff.mp hm')
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h1 h2
    ext i
    fin_cases i <;> simp <;> omega
  · exact Or.inl (Finset.sum_eq_zero fun m hm => ite_eq_right fun h' => h ⟨m, hm, h'.symm⟩)

theorem homogeneous_height_bound_proof : homogeneous_height_bound := by
  intro g n F _ _ P hP hB
  refine ⟨(natDegree_bounded_by_totalDegree_algebraic_height_bounds_2 P).trans hB.1, fun k => ?_⟩
  rcases coeff_of_homogeneous_univariate hP k with h | ⟨m, h⟩
  · rw [h, height_zero_height_bound_algebraic_independence]
    exact Nat.cast_nonneg g
  · rw [h]
    exact hB.2 m

end valuation_height_bounds_4.algebraic_height_bounds
