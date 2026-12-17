module
public import Proofs.transcendental_growth_bound
public import Proofs.alg_indep_ratios
public import Proofs.algebraic_independence_transcendence

@[expose] public section

namespace bounded_height_framework.distance_completeness
open proper_integral_group_object_etale_derivations_galois_spectrum

theorem implication_chain_b_main_result : transcendence_basis_filtration_degree := by
  intro hP hE hD hC k _ _ V A hA
  by_cases h : Algebra.IsAlgebraic (transcendence_basis_filtration_degree.fraction_field_of_filtration A) V.K
  · obtain ⟨m, s, s', hs, hind⟩ := transcendence_basis_filtration_degree.exists_algebraically_independent_ratios_transcendence_basis_filtration_degree hE hD A h
    obtain ⟨m₀, hm₀, f₀, hf₀, hs₀⟩ := transcendence_basis_filtration_degree.nondegenerate_exists_positive_degree A hA
    exact transcendence_basis_filtration_degree.algebraic_independence_existence_transcendence_basis_filtration_degree A m s s' (fun i => (hs i).2) hind hm₀ hf₀ hs₀
  · rw [Algebra.isAlgebraic_def] at h
    simp only [not_forall] at h
    obtain ⟨y, hy⟩ := h
    exact absurd hA (transcendence_basis_filtration_degree.transcendental_not_polynomial_growth hP hE hD hC A hy)

end bounded_height_framework.distance_completeness
