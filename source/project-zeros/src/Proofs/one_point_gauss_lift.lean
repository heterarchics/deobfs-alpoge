module

public import Proofs.quadratic_embedding_construction
public import Proofs.valuation_approximation_decomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
open full_equivalence_data
def param_to_point (v : finsupp_zmod_p p) : OnePoint (ZMod p) → finsupp_zmod_p p
  | OnePoint.infty => lmap_domain_finsupp nat_succ_embedding v
  | (s : ZMod p) => e p 0 + s • lmap_domain_finsupp nat_succ_embedding v
open Classical in
def lift_to_probabilistic_independence_bounds (z : OnePoint (ZMod p) → M.F) : linear_recurrence_and_polynomial_bounds p M :=
  complex_place_gaussian_factor p (Finset.univ.map (onepoint_embedding_zmodp_to_k p)) fun v => z (Function.invFun (onepoint_embedding_zmodp_to_k p) v)
def full_equivalence_data.evaluate_component_probabilistic_independence_bounds (X : full_equivalence_data a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : finsupp_zmod_p p) : M.F :=
  (lift_to_probabilistic_independence_bounds fun s => X.F (param_to_point v s)).proj_map_x j (0 : K) (choose_valuation_data p X.top_relation j θ ϱ)

end entropy_decomposition_determinant.probabilistic_independence_bounds
