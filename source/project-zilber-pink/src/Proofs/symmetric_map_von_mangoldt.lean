import Mathlib
import Proofs.uniformization_admissibility
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem sym_preserves_symmetry {G : ℕ} (v : upper_triangle_function G) : (sym v).IsSymm := IsSymm.ext fun i j => by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
  · rfl
  · simp only [sym, of_apply, dif_pos h.le, dif_neg h.not_ge]
theorem sym_is_symm_inv {G : ℕ} {τ : triplet_structure G} (h : τ.IsSymm) : sym (restrict_upper τ) = τ := by
  ext i j
  by_cases e : i ≤ j
  · simp only [sym, of_apply, dif_pos e, restrict_upper]
  · simp only [sym, of_apply, dif_neg e, restrict_upper, h.apply]
theorem sym_inv_x {G : ℕ} (v : upper_triangle_function G) : restrict_upper (sym v) = v := funext fun p => by simp only [restrict_upper, sym, of_apply, dif_pos p.2]
theorem sym_linear_symmetric_maps_and_von_mangoldt_structure {G : ℕ} (v z : upper_triangle_function G) (t : ℂ) : sym (v + t • z) = sym v + t • sym z := by
  ext i j
  by_cases e : i ≤ j <;> simp [sym, e]

end theta_series_lie_algebra.good_uniformization_hypotheses.symmetric_maps_and_von_mangoldt_structure
