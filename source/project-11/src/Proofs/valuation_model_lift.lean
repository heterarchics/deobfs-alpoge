module

public import Proofs.empty_module_6

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

structure valuation_model_structure_entropy_decomposition_determinant where
  J : functional_on_states_type pair_index_type_entropy_decomposition_determinant
  Δ : ℕ → functional_on_states_type pair_index_type_entropy_decomposition_determinant
  M : finite_strict_complete_distance.{0} ℚ
  F : path_x pair_index_type_entropy_decomposition_determinant → M.F
  model : entropy_axioms_full path_x.is_admissible_path_admissible_path_inner_product J Δ
  rep : homogeneous_eval_membership_relation path_x.is_admissible_path_admissible_path_inner_product J M F
  gen : ∀ (ι : Type) [Fintype ι], M.approximable_set_matroid_filtration_valuation (step_set_of_sub path_x.is_admissible_path_admissible_path_inner_product F) ι = Set.univ
  prod : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product F
  add : ∀ I I' (x x' : path_x pair_index_type_entropy_decomposition_determinant), x.is_valid_path I → x'.is_valid_path I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : path_x pair_index_type_entropy_decomposition_determinant), x.is_valid_path I → F (x.lift ϱ I) = (ϱ • F (path_x.F (setoid_ker_on_subset I))) ⊞₂ F x
  lift_distance_preserved : ∀ (ϱ : ℝ≥0) I (x x' : path_x pair_index_type_entropy_decomposition_determinant), x.is_valid_path I → x'.is_valid_path I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')

def mass_distribution_structure_entropy_decomposition_determinant_3.tendsto_lift_limit (m : mass_distribution_structure_entropy_decomposition_determinant_3 pair_index_type_entropy_decomposition_determinant) (J : functional_on_states_type pair_index_type_entropy_decomposition_determinant) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : zeta_function_structure pair_index_type_entropy_decomposition_determinant ρ κ) (I : Finset pair_index_type_entropy_decomposition_determinant),
    s.is_basis_x path_x.is_admissible_path_admissible_path_inner_product → s.is_pull_family I →
      Tendsto (fun ϱ : ℝ => integrated_step_function m.F (s.map_tuples (path_x.lift ϱ I))) atTop (𝓝 (J s))

end entropy_decomposition_determinant
