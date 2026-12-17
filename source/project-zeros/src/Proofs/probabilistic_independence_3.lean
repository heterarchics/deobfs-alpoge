module
public import Proofs.probabilistic_energy_bounds
public import Proofs.inductive_density_approximation
import Proofs.almost_everywhere_iterate_bounds
import Proofs.witness_level_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem implies_probabilistic_independence_bounds_3 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a c → paired_relation_structure d n C₀ j a' C' :=
  filtration_data_field_galois_approximation.iterate_reduction hA h₀ hj a'
theorem implies_probabilistic_independence_bounds_4 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, paired_relation_structure d n C₀ j a c → level_4_approximation_property d n C₀ j a' C' :=
  filtration_data_field_galois_approximation.scaled_cardinality hA h₀ hj a'
theorem existence_of_witness_with_propagation {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ,
      level_4_approximation_property d n C₀ j a c → eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a c → four_distinct_indices d n C₀ j a' C' :=
  filtration_data_field_galois_approximation.fourier_inversion hA h₀ hj a'
theorem implies_shift_probabilistic_independence_bounds {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, four_distinct_indices d n C₀ j a c → eventually_rational_approximation_probabilistic_independence_bounds d n C₀ (j + 1) a' C' :=
  filtration_data_field_galois_approximation.existence_of_good_E hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem base_case_probabilistic_independence_bounds_4 (a : ℕ) : eventually_rational_approximation_probabilistic_independence_bounds d n C₀ 0 a 0 :=
  filtration_data_field_galois_approximation.base_case_relation_good_regime_eventual_bounds hA a

end entropy_decomposition_determinant.probabilistic_independence_bounds
