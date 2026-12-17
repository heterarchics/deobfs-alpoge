import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.elliptic_curve_torsion_frame
import Proofs.nonsingular_point_map

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.C

open WeierstrassCurve.Affine elliptic_torsion_conjecture.C.frame_invariants

theorem trivial_namespace_membership : elliptic_torsion_conjecture.C.field_ring_hom_injective_nonsingular_lift := by
  intro saturation_set h_product_finite_3 _ _ _ _ _ φ l
  have hW : (augmented_label l).toAffine.map φ = (augmented_label (φ l)).toAffine := by
    ext <;> simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one]
  have subgroup_finiteness_property_base : ∀ x y : saturation_set, (augmented_label l).toAffine.Nonsingular x y →
      (augmented_label (φ l)).toAffine.Nonsingular (φ x) ((fun _ y => φ y) x y) := by
    intro x y h
    rw [← hW]
    exact ((augmented_label l).toAffine.map_nonsingular φ.injective x y).2 h
  have hneg : ∀ x y : saturation_set, (fun _ y => φ y) x ((augmented_label l).toAffine.negY x y) =
      (augmented_label (φ l)).toAffine.negY (φ x) ((fun _ y => φ y) x y) := by
    intro x y
    rw [← hW]
    exact ((augmented_label l).toAffine.map_negY φ x y).symm
  have eventually_near_zero_2 : ∀ x1 c0_prime_bound one_le_y_x y2 : saturation_set, (augmented_label l).toAffine.Equation x1 one_le_y_x →
      (augmented_label l).toAffine.Equation c0_prime_bound y2 → ¬(x1 = c0_prime_bound ∧ one_le_y_x = (augmented_label l).toAffine.negY c0_prime_bound y2) →
      (augmented_label (φ l)).toAffine.slope (φ x1) (φ c0_prime_bound) ((fun _ y => φ y) x1 one_le_y_x) ((fun _ y => φ y) c0_prime_bound y2) =
        φ ((augmented_label l).toAffine.slope x1 c0_prime_bound one_le_y_x y2) := by
    intro x1 c0_prime_bound one_le_y_x y2 _ _ _
    rw [← hW]
    exact (augmented_label l).toAffine.map_slope φ x1 c0_prime_bound one_le_y_x y2
  have h_addx_commutes : ∀ x1 c0_prime_bound t : saturation_set, φ ((augmented_label l).toAffine.addX x1 c0_prime_bound t) =
      (augmented_label (φ l)).toAffine.addX (φ x1) (φ c0_prime_bound) (φ t) := by
    intro x1 c0_prime_bound t
    rw [← hW]
    exact ((augmented_label l).toAffine.map_addX φ x1 c0_prime_bound t).symm
  have h_prime_lower_bound : ∀ x1 c0_prime_bound one_le_y_x t : saturation_set,
      (fun _ y => φ y) ((augmented_label l).toAffine.addX x1 c0_prime_bound t) ((augmented_label l).toAffine.addY x1 c0_prime_bound one_le_y_x t) =
        (augmented_label (φ l)).toAffine.addY (φ x1) (φ c0_prime_bound) ((fun _ y => φ y) x1 one_le_y_x) (φ t) := by
    intro x1 c0_prime_bound one_le_y_x t
    rw [← hW]
    exact ((augmented_label l).toAffine.map_addY φ x1 one_le_y_x c0_prime_bound t).symm
  have injective_y : ∀ x : saturation_set, Function.Injective ((fun _ y => φ y) x) := fun _ => φ.injective
  refine ⟨AddMonoidHom.mk' (map_2 φ (fun _ y => φ y) subgroup_finiteness_property_base)
      (map_nonsingular_points_additive φ (fun _ y => φ y) φ subgroup_finiteness_property_base hneg φ.injective injective_y eventually_near_zero_2 h_addx_commutes h_prime_lower_bound),
    map_nonsingular_points_injective φ (fun _ y => φ y) subgroup_finiteness_property_base φ.injective injective_y, fun x y h => ⟨subgroup_finiteness_property_base x y h, rfl⟩⟩

end elliptic_torsion_conjecture.C
