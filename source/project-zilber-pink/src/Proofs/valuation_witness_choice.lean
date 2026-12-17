module
public import Proofs.valuation_approximation_bounds
public import Proofs.ultrafilter_log_bound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)
def valuation_subring_from_prime_ideal_valuation_galois_descent : transcendental_witness → S.embedding_data_witness_weighted_valuation_2
  | .fin u => (S.exists_structure_with_surjection u).choose
  | .inf u => (S.exists_and u).choose
def scaled_y0 (u : ℕ → ℕ) : S.family_of_points → (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).B := (S.exists_structure_with_surjection u).choose_spec.choose
theorem finite_case_property {u} (h : (transcendental_witness.fin u).base_change_data R) : embedding_data_witness_weighted_valuation_3 u (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)) (S.scaled_y0 u) :=
  ((S.exists_structure_with_surjection u).choose_spec.choose_spec h).2
theorem inf_valuation_property {u} (h : (transcendental_witness.inf u).base_change_data R) : height_pairing_axioms u (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf u)) :=
  ((S.exists_and u).choose_spec h).2
theorem f_prime_additive : ∀ {𝔭 : transcendental_witness}, 𝔭.base_change_data R → (S.valuation_subring_from_prime_ideal_valuation_galois_descent 𝔭).entropy_admissibility
  | .fin u, h => ((S.exists_structure_with_surjection u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.exists_and u).choose_spec h).1
def u₀ (R : ultrafilter_growth_data) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def valuation_weight_function_infinite_case (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf (u₀ R))).eval_right_branch y
  ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.inf (u₀ R))).ν ((R.weight_function_sieve_bilinear_intersection_axioms fun i => Real.log (c i / a i)).toNNReal • z))
end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
