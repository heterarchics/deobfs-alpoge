import Proofs.adjugate_height_bound_2
import Proofs.homogenize_height_bounds

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound

open NumberField Height MvPolynomial Module

namespace monomial_eval_height_bound

theorem mem_degree_eq {q D : ℕ} {μ : Fin q →₀ ℕ} (h : μ ∈ antidiagonal_finsupp q D) : μ.degree = D := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
  rw [Finsupp.degree_eq_sum]
  simpa using Finset.Nat.mem_antidiagonalTuple.mp ht

theorem monomial_coeff_sum_le_one {σ : Type*} (μ : σ →₀ ℕ) :
    ∑ s ∈ (monomial μ (1 : ℤ)).support, |((monomial μ (1 : ℤ)).coeff s : ℝ)| ≤ 1 := by
  classical
  simp [support_monomial]

theorem mul_height_bound_monomial_eq_one (F : Type) [Field F] [NumberField F] (q D : ℕ) :
    max (mulHeightBound fun μ : antidiagonal_finsupp q D => monomial μ.1 (1 : F)) 1 = 1 := by
  refine le_antisymm ?_ (le_max_right _ _)
  have h := bounded_height_framework.V.main_estimates_and_descent.mul_height_bound_by_coeff_sum (F := F)
    (fun μ : antidiagonal_finsupp q D => monomial μ.1 (1 : ℤ)) le_rfl fun μ => monomial_coeff_sum_le_one μ.1
  simpa [map_monomial] using h

end monomial_eval_height_bound

theorem degree_and_coeff_lemmas : monomial_eval_height_bound := by
  intro F _ _ q D x
  have hhom : ∀ μ : antidiagonal_finsupp q D, (monomial μ.1 (1 : F)).IsHomogeneous D :=
    fun μ => isHomogeneous_monomial _ (monomial_eval_height_bound.mem_degree_eq μ.2)
  have key := logHeight_eval_le hhom x
  rw [monomial_eval_height_bound.mul_height_bound_monomial_eq_one, Real.log_one, zero_add] at key
  exact key

end bounded_height_framework.decomposition_data_divisor_weight_renamings.adjugate_height_bound
