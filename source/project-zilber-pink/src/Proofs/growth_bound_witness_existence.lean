import Proofs.vita_tower_hypothesis_chain
import Proofs.tower_exp_approximation

noncomputable section
namespace bounded_height_framework.E
open entropy_decomposition_determinant

def growth_bound_prop_approximation_framework : Prop := ∀ n m : ℕ, n ≤ m → SubmoduleExpression 2000 n ≤ tower_double_exp_approximation_framework m

def existence_of_witness_prop_approximation_framework_2 : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A), d.good_curve_structure 2000 →
  ∀ (n m : ℕ) (J : ℝ), n ≤ m → (tower_double_exp_approximation_framework m : ℝ) ≤ J →
    ∃ W : main_construction_data_additive_combinatorics_sieve d n, W.J = J ∧ W.c₀ = 2000 ∧ W.b = coefficient_sum_norm 2000 n ∧ W.C = composite_bound_approximation_framework 2000 n ∧ W ∈ {W : main_construction_data_additive_combinatorics_sieve d n | spec_condition_a ≤ W.t}

theorem growth_bound_implies_witness_existence (hW : existence_of_witness_prop_approximation_framework_3) (hF : growth_bound_prop_approximation_framework) : existence_of_witness_prop_approximation_framework_2 := by
  intro A d hd n m J hnm left_kernel_of_one_minus_eps
  refine hW d 2000 2000 hd (by norm_num) n J ?_
  exact le_trans (by exact_mod_cast hF n m hnm) left_kernel_of_one_minus_eps

end bounded_height_framework.E
