module

public import Proofs.homogeneous_system_bounds
import Proofs.polynomial_resultant_ideal_membership

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial

namespace radical_ideal_variables

theorem variable_in_radical_of_span {K : Type} [Field K] {q : ℕ} {α : Type} (ω : α → MvPolynomial (Fin q) K)
    (h : ∀ t : Fin q → AlgebraicClosure K, (∀ a, aeval t (ω a) = 0) → t = 0) (j : Fin q) :
    X j ∈ (Ideal.span (Set.range ω)).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
  intro t ht
  have height_of_finite_family_nonneg : t = 0 := h t fun a => ht _ (Ideal.subset_span ⟨a, rfl⟩)
  simp [height_of_finite_family_nonneg]

theorem uniform_radical_power {K : Type} [Field K] {q : ℕ} (J : Ideal (MvPolynomial (Fin q) K))
    (h : ∀ j, X j ∈ J.radical) : ∃ k : ℕ, ∀ j, X j ^ k ∈ J := by
  choose k hk using h
  exact ⟨Finset.univ.sup k, fun j => J.pow_mem_of_pow_mem (hk j) (Finset.le_sup (Finset.mem_univ j))⟩

theorem homogeneous_degree_one_in_zero_vars {K : Type} [Field K] (g : MvPolynomial (Fin 0) K) (hg : g.IsHomogeneous 1) :
    g = 0 := by
  ext μ
  refine (hg.coeff_eq_zero ?_).trans (by simp)
  rw [Subsingleton.elim μ 0]
  simp

end radical_ideal_variables

theorem main_result_instance_main_development : radical_ideal_variables := by
  intro K _ q m α _ ω _ h
  obtain ⟨k, hk⟩ := radical_ideal_variables.uniform_radical_power _ (radical_ideal_variables.variable_in_radical_of_span ω h)
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact ⟨1, fun g hg => by rw [radical_ideal_variables.homogeneous_degree_one_in_zero_vars g hg]; exact zero_mem _⟩
  · exact ⟨q * k, effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition.homogeneous_degree_multiple_in_ideal_instance K q k _ hq hk⟩

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
