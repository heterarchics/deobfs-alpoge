module

public import Proofs.energy_decrease_bounds
public import Proofs.probabilistic_independence_bounds_8
import Proofs.diophantine_approximation_bounds_4
import Proofs.rat_approximation_steps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem implies_probabilistic_independence_bounds_3 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a c → paired_orthogonality d n C₀ j a' C' :=
  chain_of_boxes.computable_binary_composition_computable_function_closure_5 hA h₀ hj a'
theorem implies_probabilistic_independence_bounds_4 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, paired_orthogonality d n C₀ j a c → eventually_rat_approximation_pow4 d n C₀ j a' C' :=
  chain_of_boxes.main_comparison hA h₀ hj a'
theorem and_implies_probabilistic_independence_bounds_3 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, eventually_rat_approximation_pow4 d n C₀ j a c → eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ j a c → four_distinct_indices d n C₀ j a' C' :=
  chain_of_boxes.step_5a17_reduction hA h₀ hj a'
theorem implies_shift_probabilistic_independence_bounds {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, four_distinct_indices d n C₀ j a c → eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ (j + 1) a' C' :=
  chain_of_boxes.step_2a5_reduction hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem base_case_probabilistic_independence_bounds_4 (a : ℕ) : eventually_rational_approximation_property_probabilistic_independence_bounds_2 d n C₀ 0 a 0 :=
  chain_of_boxes.base_case_predicate hA a

end entropy_decomposition_determinant.probabilistic_independence_bounds
