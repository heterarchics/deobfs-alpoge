module

public import Proofs.convex_cone_partial_sums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

class admissible_structure_entropy_decomposition_determinant.IsDense {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.sub_approximation_closure W.step_family ι = Set.univ
  lambda_at_least_100 : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace probabilistic_independence_bounds
variable {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ Δ : Type}

theorem scalar_mul_commute_probabilistic_independence_bounds : ∀ (g : equiv_relabeling_as_monodromy_matrix) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y :=
  W.action_commutes_with_smul
instance : SMulCommClass equiv_relabeling_as_monodromy_matrix ℝ≥0 W.M.F := ⟨scalar_mul_commute_probabilistic_independence_bounds W⟩

def kernel_quotient_path_construction (Z : product_finite_type → Γ) : W.M.F := W.F (path_x.F (Setoid.ker Z))
def indexed_module_construction (I : Finset pair_index_type_entropy_decomposition_determinant) : W.M.F := W.F (path_x.transcendence_degree ⊤ I)
def partition_block.top (B : partition_block) : W.M.F := W.F (path_x.F B.block_to_move)
def partition_block.tag_negate (B : partition_block) : W.M.F := B.g • indexed_module_construction W B.I
def step_in_unit_submodule (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.sub_approximation_closure W.step_family Unit
def disjoint_complement_family (I : Finset pair_index_type_entropy_decomposition_determinant) : Set (W.M.Sub Unit) :=
  {U | ∃ I', Disjoint I I' ∧ U ∈ step_function_set path_x.is_admissible_path_admissible_path_inner_product W.F I'}
def is_disjoint_from (I : Finset pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop :=
  S ∈ W.M.sub_approximation_closure (disjoint_complement_family W I) ι
def all_steps_in_complement_family (I : Finset pair_index_type_entropy_decomposition_determinant) (y : W.M.F) : Prop := ∀ t, is_disjoint_from W I (y.step t)
def partition_block.twisted_all_steps_in_complement (B : partition_block) (y : W.M.F) : Prop := all_steps_in_complement_family W B.I (B.g⁻¹ • y)
def subgaussian_moment_bound {L : Type} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) : Prop :=
  ∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) x.pushforward_measure ∧
  ∫ t, t ^ (2 * k) ∂x.pushforward_measure ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * norm_from_origin x ^ (2 * k)

end probabilistic_independence_bounds
end entropy_decomposition_determinant
