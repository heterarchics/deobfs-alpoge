module

public import Proofs.matroid_filtration_valuation
public import Proofs.lattice_eval_orthogonal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M N P : finite_strict_complete_distance.{u} R}
open normed_smul_metric_space
section section_context_2
variable (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) (h : ∀ A : M.Sub Unit, theta_log_map (M := N) (φ.app Unit A) = theta_log_map A)
@[simp] theorem isometry_step_commutes (x : M.F) (a : ℝ) : (lift_filter_from_submodule φ h x).step a = φ.app Unit (x.step a) := rfl
theorem map_is_isometry_matroid_filtration_valuation : Isometry (lift_filter_from_submodule φ h) :=
  step_function_structure_entropy_decomposition_determinant.map_is_isometry_orthogonal_pair_lattice_steps _ h φ.hom_map_top_hom_submodule_lattice_action_3 φ.hom_map_inf_hom_submodule_lattice_action_3
theorem map_preserves_addition_matroid_filtration_valuation (x y : M.F) : lift_filter_from_submodule φ h (x ⊞₂ y) = lift_filter_from_submodule φ h x ⊞₂ lift_filter_from_submodule φ h y :=
  step_function_structure_entropy_decomposition_determinant.midpoint_commutes_unconditionally _ h _ φ.hom_map_inf_hom_submodule_lattice_action_3 x y
theorem map_preserves_smul (t : ℝ≥0) (x : M.F) : lift_filter_from_submodule φ h (t • x) = t • lift_filter_from_submodule φ h x :=
  step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ h _ t x
theorem map_preserves_zero_matroid_filtration_valuation : lift_filter_from_submodule φ h 0 = 0 :=
  step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps _ h _
theorem map_preserves_distance_matroid_filtration_valuation (x y : M.F) : fin_sum_inclusion (lift_filter_from_submodule φ h x) (lift_filter_from_submodule φ h y) = fin_sum_inclusion x y :=
  step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ h _ φ.hom_map_inf_hom_submodule_lattice_action_3 x y
theorem isometry_preserves_norm_probabilistic_independence_bounds_3 (x : M.F) : (lift_filter_from_submodule φ h x).measure_m_equals_opaque_constant = x.measure_m_equals_opaque_constant :=
  step_function_structure_entropy_decomposition_determinant.map_preserves_measure _ h _ x
theorem isometry_commutes_with (A : ℝ≥0) (x : M.F) : lift_filter_from_submodule φ h (x.is_rat_trunc A) = (lift_filter_from_submodule φ h x).is_rat_trunc A :=
  step_function_structure_entropy_decomposition_determinant.f_commutes_with _ h _ A x
theorem map_preserves_relation_matroid_filtration_valuation {x x' : M.F} (e : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (lift_filter_from_submodule φ h x) (lift_filter_from_submodule φ h x') :=
  e.map_step_function _ h _ <| (map_is_isometry_matroid_filtration_valuation φ h).dist_eq x x'
end section_context_2

structure group_action_on_matroid (G : Type) [Group G] (M : finite_strict_complete_distance.{u} R) extends matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid G M.tomatroid_structure_entropy_decomposition_determinant_4 where
  theta_log_map : ∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.theta_log_map (M := M) ((hom g).app ι S) = finite_strict_complete_distance.theta_log_map S
namespace group_action_on_matroid
variable {G : Type} [Group G] (a : group_action_on_matroid G M)
theorem hom_is_group_hom (g : G) : preserves_length (a.hom g) := a.theta_log_map g
def to_module_map (g : G) (x : M.F) : M.F := lift_filter_from_submodule (a.hom g) (a.theta_log_map g Unit) x
@[simp] theorem step_eval_eq (g : G) (x : M.F) (c : ℝ) :
    (a.to_module_map g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem group_action_identity_group_action_on_filtration (x : M.F) : a.to_module_map 1 x = x :=
  step_function_structure_entropy_decomposition_determinant.ext <| funext fun _ => a.one Unit _
theorem group_action_mul_group_action_on_filtration (g h : G) (x : M.F) : a.to_module_map (g * h) x = a.to_module_map g (a.to_module_map h x) :=
  step_function_structure_entropy_decomposition_determinant.ext <| funext fun _ => a.mul g h Unit _
@[reducible] def mul_action_instance_group_action_on_points : MulAction G M.F where
  smul := a.to_module_map
  one_smul := a.group_action_identity_group_action_on_filtration
  mul_smul := a.group_action_mul_group_action_on_filtration
theorem equivariant_map_additive (g : G) (x y : M.F) : a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y :=
  map_preserves_addition_matroid_filtration_valuation _ _ x y
theorem determinant_zero (g : G) : a.to_module_map g 0 = 0 :=
  map_preserves_zero_matroid_filtration_valuation _ _
def preimage_2 {H : Type} [Group H] (f : H →* G) : group_action_on_matroid H M := ⟨a.togroup_action_on_matroid.preimage_2 f, fun h => a.theta_log_map (f h)⟩
@[simp] theorem map_smul_eq_smul_comp {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.preimage_2 f).to_module_map h x = a.to_module_map (f h) x := rfl
end group_action_on_matroid
end finite_strict_complete_distance

end entropy_decomposition_determinant
