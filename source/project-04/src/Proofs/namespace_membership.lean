import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.elliptic_curve_torsion_frame
import Proofs.nonsingular_point_map

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.C

open WeierstrassCurve.Affine elliptic_torsion_conjecture.C.frame_invariants

theorem trivial_namespace_membership : elliptic_torsion_conjecture.C.field_ring_hom_injective_nonsingular_lift := by
  intro product_finite_type h_product_finite _ _ _ _ _ φ l
  have hW : (augmented_label l).toAffine.map φ = (augmented_label (φ l)).toAffine := by
    ext <;> simp [augmented_label, a_le_t_minus_invR_times_J_t_eq_one]
  have poincare_series_poincare_series_automorphic_2 : ∀ x y : product_finite_type, (augmented_label l).toAffine.Nonsingular x y →
      (augmented_label (φ l)).toAffine.Nonsingular (φ x) ((fun _ y => φ y) x y) := by
    intro x y h
    rw [← hW]
    exact ((augmented_label l).toAffine.map_nonsingular φ.injective x y).2 h
  have hneg : ∀ x y : product_finite_type, (fun _ y => φ y) x ((augmented_label l).toAffine.negY x y) =
      (augmented_label (φ l)).toAffine.negY (φ x) ((fun _ y => φ y) x y) := by
    intro x y
    rw [← hW]
    exact ((augmented_label l).toAffine.map_negY φ x y).symm
  have eventually_near_zero_3 : ∀ x1 C0prime_lower_bound parameter_y_at_least_one y2 : product_finite_type, (augmented_label l).toAffine.Equation x1 parameter_y_at_least_one →
      (augmented_label l).toAffine.Equation C0prime_lower_bound y2 → ¬(x1 = C0prime_lower_bound ∧ parameter_y_at_least_one = (augmented_label l).toAffine.negY C0prime_lower_bound y2) →
      (augmented_label (φ l)).toAffine.slope (φ x1) (φ C0prime_lower_bound) ((fun _ y => φ y) x1 parameter_y_at_least_one) ((fun _ y => φ y) C0prime_lower_bound y2) =
        φ ((augmented_label l).toAffine.slope x1 C0prime_lower_bound parameter_y_at_least_one y2) := by
    intro x1 C0prime_lower_bound parameter_y_at_least_one y2 _ _ _
    rw [← hW]
    exact (augmented_label l).toAffine.map_slope φ x1 C0prime_lower_bound parameter_y_at_least_one y2
  have h_addx_commutes : ∀ x1 C0prime_lower_bound t : product_finite_type, φ ((augmented_label l).toAffine.addX x1 C0prime_lower_bound t) =
      (augmented_label (φ l)).toAffine.addX (φ x1) (φ C0prime_lower_bound) (φ t) := by
    intro x1 C0prime_lower_bound t
    rw [← hW]
    exact ((augmented_label l).toAffine.map_addX φ x1 C0prime_lower_bound t).symm
  have h_prime_lower_bound : ∀ x1 C0prime_lower_bound parameter_y_at_least_one t : product_finite_type,
      (fun _ y => φ y) ((augmented_label l).toAffine.addX x1 C0prime_lower_bound t) ((augmented_label l).toAffine.addY x1 C0prime_lower_bound parameter_y_at_least_one t) =
        (augmented_label (φ l)).toAffine.addY (φ x1) (φ C0prime_lower_bound) ((fun _ y => φ y) x1 parameter_y_at_least_one) (φ t) := by
    intro x1 C0prime_lower_bound parameter_y_at_least_one t
    rw [← hW]
    exact ((augmented_label l).toAffine.map_addY φ x1 parameter_y_at_least_one C0prime_lower_bound t).symm
  have injective_y : ∀ x : product_finite_type, Function.Injective ((fun _ y => φ y) x) := fun _ => φ.injective
  refine ⟨AddMonoidHom.mk' (map_3 φ (fun _ y => φ y) poincare_series_poincare_series_automorphic_2)
      (map_nonsingular_points_additive φ (fun _ y => φ y) φ poincare_series_poincare_series_automorphic_2 hneg φ.injective injective_y eventually_near_zero_3 h_addx_commutes h_prime_lower_bound),
    map_nonsingular_points_injective φ (fun _ y => φ y) poincare_series_poincare_series_automorphic_2 φ.injective injective_y, fun x y h => ⟨poincare_series_poincare_series_automorphic_2 x y h, rfl⟩⟩

end elliptic_torsion_conjecture.C
