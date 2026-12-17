module

public import Proofs.filtration_measure_construction

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : main_structure_spectral_character_approximation L}

def corrected_difference_map (F : E.filtration_data_diophantine_approximation_main_10) (j : Fin F.S.r) : product_finite_type → vec_mod_q E.w.D (F.S.N j) :=
  fun ω => F.X.X' j ω - modular_action_structure.modular_frame_parameters.reduce_mod_q (F.S.N j) (F.X.U ω j)

def weighted_sum_of_corrected_maps (F : E.filtration_data_diophantine_approximation_main_10) : E.w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • kernel_quotient_path_construction E.w.W (corrected_difference_map F j)

def weighted_sum_of_U_maps (F : E.filtration_data_diophantine_approximation_main_10) : E.w.W.M.F :=
  span_of_finset_pairwise Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • kernel_quotient_path_construction E.w.W (fun ω => F.X.U ω j)

def scaled_composite_construction (F : E.filtration_data_diophantine_approximation_main_10) : E.w.W.M.F :=
  E.A • E.product_construction_diophantine_approximation_main_10 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.frame_determinant_bounded) (fun j ω => F.X.U ω j)

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds

end
