module
public import Proofs.homogeneous_ideal_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open MvPolynomial

theorem finsupp_degree_nk_exists_coord_ge_k {n k : ℕ} (hn : 0 < n) (μ : Fin n →₀ ℕ) (hμ : μ.degree = n * k) :
    ∃ j, k ≤ μ j := by
  by_contra h
  push Not at h
  have kernel_nonzero : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∑ j, μ j < ∑ _j : Fin n, k := Finset.sum_lt_sum_of_nonempty kernel_nonzero fun j _ => h j
  rw [← Finsupp.degree_eq_sum, hμ] at hlt
  simp at hlt

theorem monomial_in_ideal_if_coord_ge_k {K : Type} [Field K] {n k : ℕ} (J : Ideal (MvPolynomial (Fin n) K))
    (left_kernel_of_one_minus_eps : ∀ j, X j ^ k ∈ J) (μ : Fin n →₀ ℕ) (c : K) {j : Fin n} (hj : k ≤ μ j) : monomial μ c ∈ J := by
  have hle : Finsupp.single j k ≤ μ := Finsupp.single_le_iff.mpr hj
  have hμ : monomial μ c = X j ^ k * monomial (μ - Finsupp.single j k) c := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
  rw [hμ]
  exact J.mul_mem_right _ (left_kernel_of_one_minus_eps j)

theorem homogeneous_degree_multiple_in_ideal_instance : homogeneous_degree_multiple_in_ideal := by
  intro K _ n k J hn left_kernel_of_one_minus_eps q hq
  rw [q.as_sum]
  refine J.sum_mem fun μ hμ => ?_
  have hd : μ.degree = n * k := by
    have := hq (mem_support_iff.mp hμ)
    rwa [Finsupp.degree_eq_weight_one]
  obtain ⟨j, hj⟩ := finsupp_degree_nk_exists_coord_ge_k hn μ hd
  exact monomial_in_ideal_if_coord_ge_k J left_kernel_of_one_minus_eps μ _ hj

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
