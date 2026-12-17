module

public import Proofs.matroid_valuation_modular
public import Proofs.lattice_eval_norm_properties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M N P : finite_strict_complete_distance.{u} R}
open normed_smul_metric_space
section section_context
variable (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) (h : ∀ A : M.Sub Unit, log_cubed_bound (M := N) (φ.app Unit A) = log_cubed_bound A)
@[simp] theorem isometry_step_commutes (x : M.F) (a : ℝ) : (cone_maps_to_cone φ h x).step a = φ.app Unit (x.step a) := rfl
theorem isometry_is_isometry : Isometry (cone_maps_to_cone φ h) := .of_dist_eq (step_function_structure_entropy_decomposition_determinant.map_preserves_distance_orthogonal_pair_lattice_steps_2 _ _ _ φ.hom_map_inf_hom_submodule_lattice_action_2)
theorem isometry_preserves_addition_matroid_filtration_valuation (x y : M.F) : cone_maps_to_cone φ h (x ⊞₂ y) = cone_maps_to_cone φ h x ⊞₂ cone_maps_to_cone φ h y :=
  step_function_structure_entropy_decomposition_determinant.map_preserves_addition_orthogonal_pair_lattice_steps _ _ _ φ.hom_map_inf_hom_submodule_lattice_action_2 x y
theorem isometry_preserves_smul_matroid_filtration_valuation (t : ℝ≥0) (x : M.F) : cone_maps_to_cone φ h (t • x) = t • cone_maps_to_cone φ h x := step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _ t x
theorem isometry_maps_zero_to_zero_matroid_filtration_valuation : cone_maps_to_cone φ h 0 = 0 := step_function_structure_entropy_decomposition_determinant.projection_zero _ _ _
theorem isometry_preserves_distance_matroid_filtration_valuation (x y : M.F) : inner_product_form (cone_maps_to_cone φ h x) (cone_maps_to_cone φ h y) = inner_product_form x y := step_function_structure_entropy_decomposition_determinant.inner_eq_under_map _ _ _ φ.hom_map_inf_hom_submodule_lattice_action_2 x y
theorem map_preserves_first_component (x : M.F) : (cone_maps_to_cone φ h x).C_measure_equals = x.C_measure_equals := step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ _ _ x
theorem isometry_commutes_with_action (A : ℝ≥0) (x : M.F) : cone_maps_to_cone φ h (x.is_unit_dilation A) = (cone_maps_to_cone φ h x).is_unit_dilation A := step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_4 _ _ _ A x
theorem isometry_preserves_relation_iff {x x' : M.F} (e : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (cone_maps_to_cone φ h x) (cone_maps_to_cone φ h x') :=
  e.ball_map _ _ _ ((isometry_is_isometry φ h).dist_eq x x')
end section_context

structure group_action_on_matroid (G : Type) [Group G] (M : finite_strict_complete_distance.{u} R) extends matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid G M.tomatroid_structure_entropy_decomposition_determinant_2 where
  log_cubed_bound : ∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := M) ((hom g).app ι S) = finite_strict_complete_distance.log_cubed_bound S
namespace group_action_on_matroid
variable {G : Type} [Group G] (a : group_action_on_matroid G M)
theorem hom_is_group_hom (g : G) : preserves_length (a.hom g) := a.log_cubed_bound g
def to_module_map (g : G) (x : M.F) : M.F := cone_maps_to_cone (a.hom g) (a.log_cubed_bound g Unit) x
@[simp] theorem smul_step_commutes (g : G) (x : M.F) (c : ℝ) : (a.to_module_map g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem action_map_one (x : M.F) : a.to_module_map 1 x = x := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => a.one Unit _)
theorem action_map_mul (g h : G) (x : M.F) : a.to_module_map (g * h) x = a.to_module_map g (a.to_module_map h x) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => a.mul g h Unit _)
@[reducible] def mul_action_instance_group_action_on_points : MulAction G M.F where
  smul := a.to_module_map
  one_smul := a.action_map_one
  mul_smul := a.action_map_mul
theorem smul_preserves_sup (g : G) (x y : M.F) : a.to_module_map g (x ⊞₂ y) = a.to_module_map g x ⊞₂ a.to_module_map g y := isometry_preserves_addition_matroid_filtration_valuation _ _ x y
theorem smul_preserves_zero (g : G) : a.to_module_map g 0 = 0 := isometry_maps_zero_to_zero_matroid_filtration_valuation _ _
def reindex_T {H : Type} [Group H] (f : H →* G) : group_action_on_matroid H M := ⟨a.togroup_action_on_matroid.reindex_T f, fun h => a.log_cubed_bound (f h)⟩
@[simp] theorem map_smul_eq_smul_comp {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.reindex_T f).to_module_map h x = a.to_module_map (f h) x := rfl
end group_action_on_matroid
end finite_strict_complete_distance

end entropy_decomposition_determinant
