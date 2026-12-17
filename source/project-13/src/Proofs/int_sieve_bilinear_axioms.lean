import Proofs.sieve_lift_constraints_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps)
open bounded_height_framework.E.ultrafilter_data (indicator_at_offset pair_bounded_nontrivial)
open bounded_height_framework.G (partition_block is_norm_on_R2)

class has_int_sieve_bilinear_intersection_axioms_3 (σ : Type) where
  int : σ → Bool

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : has_int_sieve_bilinear_intersection_axioms_3 (is_norm_on_R2 dep) := ⟨Prod.snd⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
