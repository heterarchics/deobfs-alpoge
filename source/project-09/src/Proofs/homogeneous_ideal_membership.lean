module
public import Proofs.homogeneous_ideal_membership_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership

open MvPolynomial

namespace finsupp_degree_ideal

theorem finsupp_decompose_single {σ : Type} (μ : σ →₀ ℕ) (i : σ) (h : μ i ≠ 0) :
    μ = Finsupp.single i 1 + (μ - Finsupp.single i 1) := by
  ext j
  by_cases hj : i = j
  · subst hj
    simp
    omega
  · simp [hj]

theorem step_succ {K : Type} [Field K] {q n : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (left_kernel_of_one_minus_eps : ∀ g : MvPolynomial (Fin q) K, g.IsHomogeneous n → g ∈ J) (g : MvPolynomial (Fin q) K)
    (hg : g.IsHomogeneous (n + 1)) : g ∈ J := by
  rw [g.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have total_coeff_degree : μ.degree = n + 1 := by
    have := hg (mem_support_iff.mp hμ)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp at total_coeff_degree
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by simpa using Finsupp.ne_iff.mp hμ0
  have hsplit := finsupp_decompose_single μ i hi
  have h_prod_bound : (μ - Finsupp.single i 1).degree = n := by
    have := congrArg Finsupp.degree hsplit
    rw [map_add, Finsupp.degree_single] at this
    omega
  have hmono : monomial μ (g.coeff μ) = X i * monomial (μ - Finsupp.single i 1) (g.coeff μ) := by
    rw [X, monomial_mul_monomial, one_mul, ← hsplit]
  rw [hmono]
  exact J.mul_mem_left _ (left_kernel_of_one_minus_eps _ (isHomogeneous_monomial _ h_prod_bound))

end finsupp_degree_ideal

theorem finsupp_ideal_wrapper : finsupp_degree_ideal := by
  intro K _ q N N' J hNN' left_kernel_of_one_minus_eps
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNN'
  clear hNN'
  induction k with
  | zero => simpa using left_kernel_of_one_minus_eps
  | succ k ih => exact finsupp_degree_ideal.step_succ J ih

end bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership
