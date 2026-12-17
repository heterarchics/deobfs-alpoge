module

public import Proofs.independent_galois_extension

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure)

def base_sieve_def : E.w.W.M.F := span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)

def reindex_2 (j : Fin F.M) : product_finite_type → vec_mod_q E.w.D F.q := E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions j)

def sieve_with_X0_def (X₀ : product_finite_type → vec_mod_q E.w.D F.q) : E.w.W.M.F := E.ℛ.sieve_map_definition F.y F.q X₀ ⊞₂ F.Y_sum_component

def sieve_with_X0_full_def (X₀ : product_finite_type → vec_mod_q E.w.D F.q) : E.w.W.M.F :=
  (E.ℛ.sieve_map_definition F.sigma_r_V F.q X₀ ⊞₂ base_sieve_def F) ⊞₂ E.ℛ.sieve_map_definition F.c F.q X₀



end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds

end
