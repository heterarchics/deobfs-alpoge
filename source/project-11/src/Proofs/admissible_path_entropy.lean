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

theorem chain_property : intersection_formula path_x.is_admissible_path_admissible_path_inner_product Z.F := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨left, prod, right⟩ := step_function_structure_entropy_decomposition_determinant.step_infimum_determines_moments (L := Z.M.Sub Unit) h
  have norm : ∀ {y : path_x pair_index_type_entropy_decomposition_determinant}, y.is_valid_path I → norm_from_origin (Z.F y) ^ 2 = path_x.step_repr_inner_product_formula I y y := fun hy => by
    rw [(Z.rep.F_image_has_zero_mean is_closed_entropy_decomposition_determinant_3 Z.model ⟨I, hy⟩).2, hy.norm_sq_eq_inner_admissible_path_inner_product]
  rw [inner_product_form, Z.rep.distance_equals_finite_sum is_closed_entropy_decomposition_determinant_3 Z.model hx hx' hc, path_x.inner_polarization_admissible_path_inner_product hc.1 hc.2.1, norm hc.1,
    norm hc.2.1] at prod
  rw [h]
  exact bivariate_gaussian_invariant_under_symmetric_conditions (by rw [← left, norm hc.1, hp]) (by linarith) (by rw [← right, norm hc.2.1, hr]) a b
theorem curried_module {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ) (h : ∀ i j, (x i j).is_valid_path (c.I j)) :
    finite_strict_complete_distance.log_cubed_bound (M := Z.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      finite_strict_complete_distance.log_cubed_bound (M := Z.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i)
        ((Z.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))) := by
  let X : Option κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant := fun o => o.elim (fun _ => .zero_2) x
  have on : ∀ o j, (X o j).is_valid_path (c.I j) := fun o j => by
    cases o
    exacts [path_x.is_mono, h _ j]
  rw [← finite_strict_complete_distance.matrix_image_eq_iSup, ← finite_strict_complete_distance.matrix_image_eq_iSup]
  refine Z.rep.step_sub_eval_equality_under_jensen_swap is_closed_entropy_decomposition_determinant_3 Z.model (fun o => path_x.list_sum_admissible_path_inner_product (List.ofFn (X o)))
    (fun o => c.pow (X o)) (fun o => (c.pow_and_list_preserve_property (on o)).2) (fun o => (c.pow_and_list_preserve_property (on o)).1)
    ⟨none, c.constant_map_is_identity.2, c.constant_map_is_identity.1⟩ (fun o => ?_)
    (fun w s β hw => Z.jacobian_compat c w (fun i => X (s i)) β hw fun i => on (s i)) v some a
  rw [← (c.pow_and_list_preserve_property (on o)).2.norm_eq_zero_iff_admissible_path_inner_product, ← (c.pow_and_list_preserve_property (on o)).1.norm_eq_zero_iff_admissible_path_inner_product, c.pow_norm_eq_list_norm (on o)]

def instance_construction_modular_action_jacobian : admissible_structure_entropy_decomposition_determinant ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.exists_action_lift is_closed_entropy_decomposition_determinant_3 Z.model Z.gen).choose
  log_bound_invariant := (Z.rep.exists_action_lift is_closed_entropy_decomposition_determinant_3 Z.model Z.gen).choose_spec.1
  action_step_commute g x a h := (Z.rep.exists_action_lift is_closed_entropy_decomposition_determinant_3 Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.chain_property
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.scaling_commutes_with_embedding is_closed_entropy_decomposition_determinant_3 Z.model hx hξ
  add := Z.add
  lift := Z.lift
  lift_distance_preserved := Z.lift_distance_preserved
  power := Z.curried_module

end normalization_structure

end entropy_decomposition_determinant
