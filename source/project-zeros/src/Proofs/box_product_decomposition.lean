module

public import Proofs.weighted_sum_construction
public import Proofs.tower_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem box_product_decomposition {E : main_structure_spectral_character_approximation L} (F : E.filtration_data_diophantine_approximation_main_10) :
    ∀ {m : ℕ} (C : product_finite_type → Fin m), uniform_random_variable (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      measurable_wrt C (fun ω => (F.X.V ω, F.X.A ω)) →
      measurable_wrt (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      weighted_sum_from_structure F ⊞₂ shifted_weighted_sum_with_extra F C = base_plus_constant_weighted F := by
  intro m C hU hC dvr_unique
  rw [tower_decomposition_with_coloring.sigma_weighted_tower_decomposition F C hU hC dvr_unique, tower_decomposition_with_coloring.sigma_weighted_tower_uncolored F]
  unfold span_of_finset_pairwise
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [Finset.mem_toList, Finset.mem_range] at hj
  rw [tower_decomposition_with_coloring.tower_triple_color_eq F C hC dvr_unique hj]

end spectral_character_approximation.main_structure_spectral_character_approximation.asymptotic_growth_and_weighted_sums

end
