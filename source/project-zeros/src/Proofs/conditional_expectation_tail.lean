module

public import Proofs.weighted_sum_construction_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

def conditional_expectation_term (F : E.filtration_data_diophantine_approximation_main_10) (i : ℕ) : E.w.W.M.F :=
  if h : i < F.S.r then E.ℛ.sieve_map_definition (F.e i) F.S.frame_determinant_bounded (fun ω => F.X.U ω ⟨i, h⟩) else 0

def tail_sum_term (F : E.filtration_data_diophantine_approximation_main_10) (j : ℕ) : E.w.W.M.F :=
  span_of_finset_pairwise (Finset.range (F.S.r - j)) fun i => conditional_expectation_term F (i + j)

def wt (F : E.filtration_data_diophantine_approximation_main_10) (j : ℕ) : E.w.W.M.F := tail_sum_term F (j + 1) ⊞₂ (E.A)⁻¹ • F.sigma_weighted_sum

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction

end
