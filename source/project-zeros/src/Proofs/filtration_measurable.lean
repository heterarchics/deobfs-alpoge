module

public import Proofs.sieve_construction
public import Proofs.uniform_random_var_equiv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtration_component_measurable {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) (j : Fin F.M) :
    uniform_random_variable fun ω => (reindex_2 F j ω, fun k => F.is_bounded_element_bounded_integer_matrix_constructions k ω) := by
  exact uniform_random_variable.add_shift F.unit_interval_measure fun xs : Fin F.M → vec_mod_q E.w.D F.q₁ => fun d => (((xs j d).val : ℕ) : ZMod F.q)

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds

end
