module

public import Proofs.filtration_measure_construction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : main_structure_spectral_character_approximation L}

def weighted_sum_from_structure (F : E.filtration_data_diophantine_approximation_main_10) : E.w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • kernel_quotient_path_construction E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

def shifted_weighted_sum_with_extra (F : E.filtration_data_diophantine_approximation_main_10) {m : ℕ} (C : product_finite_type → Fin m) : E.w.W.M.F :=
  (span_of_finset_pairwise Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • kernel_quotient_path_construction E.w.W (F.X.H j)) ⊞₂
    (F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W C

def base_plus_constant_weighted (F : E.filtration_data_diophantine_approximation_main_10) : E.w.W.M.F := F.sigma_plus_vertex ⊞₂ (F.σ 0).toNNReal • kernel_quotient_path_construction E.w.W F.X.A

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums

end
