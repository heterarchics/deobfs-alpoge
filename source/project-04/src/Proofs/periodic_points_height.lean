import Proofs.projected_gl2_action
import Proofs.periodic_point_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.compatible_valuation_family_structure
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem theorem_main_implication : galois_analytic_division_framework → limit_height_properties → size_preserving_reduction → ∀ de, submodule_weight_bounds de → bounded_periodic_points_conjecture_height_comparison_framework de := by
  intro m0 implication_chain injective_derivative_and_divisibility_imply_size_preserving_reduction de h hde sigma_tendsto_at_top
  obtain ⟨c, hc, h⟩ := h hde sigma_tendsto_at_top
  obtain ⟨C, -, implication_chain⟩ := implication_chain de hde
  refine ⟨c, hc, fun K _ _ f T hT => h K f T fun x hx => ?_⟩
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.base_tag_true^[n] (option_to_vector x) ≠ 0 ∧ fatou_component f (f.base_tag_true^[n] (option_to_vector x)) = (de : ℝ) ^ n * fatou_component f (option_to_vector x) := by
    intro n
    induction n with
    | zero => exact ⟨valuation_ring_structure.vector_x_one_ne_zero x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(implication_chain K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (implication_chain K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : fatou_component f (option_to_vector x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [map_eval_eq_eval_map, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (injective_derivative_and_divisibility_imply_size_preserving_reduction de hde K f ∅).1)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))

end height_comparison_framework.compatible_valuation_family_structure
