module

public import Proofs.valuation_representative_family
public import Proofs.sequence_log_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
def eval_sparse_power_series : place_type_measure_minkowski_constructions → S.embedding_data_witness_weighted_valuation_2
  | .fin u => (S.exists_structure_with_map u).choose
  | .inf u => (S.sequence_decomposition u).choose
def scaled_y0 (u : ℕ → ℕ) : S.family_of_points → (S.eval_sparse_power_series (.fin u)).B := (S.exists_structure_with_map u).choose_spec.choose
theorem finite_case_property {u} (h : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R) : convergence_structure u (S.eval_sparse_power_series (.fin u)) (S.scaled_y0 u) :=
  ((S.exists_structure_with_map u).choose_spec.choose_spec h).2
theorem infinite_case_property {u} (h : (place_type_measure_minkowski_constructions.inf u).valid_encoding_structure_conditional_midpoint_protocol R) : subadditivity_structure u (S.eval_sparse_power_series (.inf u)) := ((S.sequence_decomposition u).choose_spec h).2
theorem f_is_additive : ∀ {𝔭 : place_type_measure_minkowski_constructions}, 𝔭.valid_encoding_structure_conditional_midpoint_protocol R → (S.eval_sparse_power_series 𝔭).entropy_admissibility
  | .fin u, h => ((S.exists_structure_with_map u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.sequence_decomposition u).choose_spec h).1
def u₀ (R : ultrafilter_growth_data) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def valuation_weight_function_infinite_case (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.eval_sparse_power_series (.inf (u₀ R))).eval_right_branch y
  ((S.eval_sparse_power_series (.inf (u₀ R))).ν ((R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (c i / a i)).toNNReal • z))
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
