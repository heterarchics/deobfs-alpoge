module
public import Proofs.jacobian_normalization_convergence
public import Proofs.admissible_group_action
import Proofs.gaussian_triangular_moments

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

namespace normalization_structure
variable (Z : normalization_structure)

theorem error_bound_for_injective_evaluation : intersection_formula path_x.exact_normal_structure Z.F := by
  intro I x x' hx hx' hc p q r hp hpq hq a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨h₁, h₂, h₃⟩ := step_function_structure_entropy_decomposition_determinant.lattice_step_inner_product_relations (x := Z.F x) (y := Z.F x') h
  have e := dist_sq_expansion_normed_cone_structure (Z.F x) (Z.F x')
  rw [Z.rep.dist_via_support is_entropy_decomposition_determinant_3 Z.model hx hx' hc, path_x.squared_expansion_admissible_path_inner_product hc.1 hc.2.1] at e
  rw [(Z.rep.eq_integral_step is_entropy_decomposition_determinant_3 Z.model hx).2, hc.1.norm_sq_eq_inner_self_admissible_path_inner_product] at h₁ e
  rw [(Z.rep.eq_integral_step is_entropy_decomposition_determinant_3 Z.model hx').2, hc.2.1.norm_sq_eq_inner_self_admissible_path_inner_product] at h₃ e
  exact (h a b).trans (invariant_of_pqr (by linarith) (by linarith) (by linarith) a b)
theorem exists_homomorphism_with_evaluation_property {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ) (h : ∀ i j, (x i j).is_valid_path (c.I j)) :
    finite_strict_complete_distance.theta_log_map (M := Z.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      finite_strict_complete_distance.theta_log_map (M := Z.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i)
        ((Z.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))) := by
  classical
  let y : Option κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant := fun o => o.elim (fun _ => path_x.integrable_zero_2) x
  have hy : ∀ o j, (y o j).is_valid_path (c.I j) := fun o j =>
    match o with | none => path_x.monotone_on_empty | some i => h i j
  have key := Z.rep.integral_invariance_under_index_swap is_entropy_decomposition_determinant_3 Z.model (fun o => path_x.list_sum_admissible_path_inner_product (List.ofFn (y o)))
    (fun o => c.pow (y o)) (fun o => (c.pow_ofFn_support (hy o)).2) (fun o => (c.pow_ofFn_support (hy o)).1)
    ⟨none, c.pow_zero_is_zero.2, c.pow_zero_is_zero.1⟩ (fun o => by
      rw [← (c.pow_ofFn_support (hy o)).2.norm_eq_zero_iff_eq_zero_x, ← (c.pow_ofFn_support (hy o)).1.norm_eq_zero_iff_eq_zero_x, c.norm_pow_eq_list_norm (hy o)])
    (fun v' o β boolean_component_weight => Z.jacobian_compat c v' (fun i => y (o i)) β boolean_component_weight fun i j => hy _ _) v some a
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image, Finset.sup_univ_eq_iSup] at key
  exact key

def instance_construction_modular_action_jacobian : admissible_structure_entropy_decomposition_determinant ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.pi_group_action_lift is_entropy_decomposition_determinant_3 Z.model Z.gen).choose
  log_bound_invariant := (Z.rep.pi_group_action_lift is_entropy_decomposition_determinant_3 Z.model Z.gen).choose_spec.1
  transfer_map_on_scaled_filtration g x a h := (Z.rep.pi_group_action_lift is_entropy_decomposition_determinant_3 Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.error_bound_for_injective_evaluation
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.F_map_scaling is_entropy_decomposition_determinant_3 Z.model hx hξ
  add := Z.add
  lift := Z.lift
  lift_distance_isometry := Z.lift_distance_isometry
  power := Z.exists_homomorphism_with_evaluation_property

end normalization_structure

end entropy_decomposition_determinant
