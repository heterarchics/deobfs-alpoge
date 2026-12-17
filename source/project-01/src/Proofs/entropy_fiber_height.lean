module

public import Proofs.ultrafilter_energy_states
public import Proofs.exponentiation_tensor_bounds
import Proofs.split_indicator_product

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open symmetric_structure_construction
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : weighted_family A) (n : ℕ) {δ h R : ℝ}

theorem degree_upper_bound_indexed_norm_entropy_fiber (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (tree_product_construction c n δ h).nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ δ + h + c.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz := by
  have h0 := c.norm_nonneg_tensor_product_filtration
  refine Real.iSup_le ?_ (by positivity)
  rintro ((_ | _) | p)
  · exact norm_zero.trans_le (by positivity)
  · exact (path_segment_nonneg_norm_equals_endpoint hh).trans_le (by linarith)
  · refine (norm_sub_le (c.d p.2) !₂[0, δ]).trans ?_
    linarith [c.component_norm_le_norm p.2, path_segment_nonneg_norm_equals_endpoint hδ]

theorem nonvanishing_of_t_component (hc : ∃ ω, c.T ω ≠ 0) {u : weighted_family A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (computable_pair_computable_function_closure_5_2 s (tree_product_construction c n δ h) u).T ≠ 0 := sym_T_nonzero_symmetric_structure_construction_2 n 0 0 hc hu

private theorem pi_bound_by_seven_indexed_norm_entropy_fiber_2 (hR : c.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) : Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) (c.norm_nonneg_tensor_product_filtration.trans hR))
    (Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg))

theorem height_bound_of_construction (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (tree_product_construction c n δ h).modified_energy_functional F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((computable_pair_computable_function_closure_5_2 (δ + h) (weighted_family.delta_family A) c).flat_energy F + (δ + h) * Real.log (Fintype.card A)) := by
  have _ := hδ
  have hu : ∃ ω, ((weighted_family.delta_family A).shift !₂[0, δ]).T ω ≠ 0 := unit_T_nonzero
  have hd : dist (!₂[0, δ + h] : grid_pair) !₂[0, δ] = h := by
    rw [dist_eq_norm, ← path_additivity_property, add_sub_cancel_left, path_segment_nonneg_norm_equals_endpoint hh]
  have h_eval_eq_11 : combined_evaluation_function (δ + h) (weighted_family.delta_family A) ((weighted_family.delta_family A).shift !₂[0, δ]) =
      (combined_evaluation_function h (weighted_family.delta_family A) (weighted_family.delta_family A)).shift !₂[0, δ] := by
    refine congruence_symmetric_structure_construction (combined_evaluation_function h (weighted_family.delta_family A) (weighted_family.delta_family A)) (funext ?_) rfl rfl
    rintro (v | v)
    · change (0 : grid_pair) + !₂[0, δ + h] = 0 + !₂[0, h] + !₂[0, δ]
      rw [add_assoc, path_additivity_property, add_comm h]
    · rfl
  have h₀ := offset_by_log_cardinality F 0 (tree_product_construction c n δ h) (weighted_family.delta_family A)
  have h₁ := sym_perturbation_bound F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h₂ := sym_bound F n (δ + h) hc hu
  have kernel_nonzero : (combined_evaluation_function 0 (tree_product_construction c n δ h) (weighted_family.delta_family A)).T ≠ 0 := sym_T_nonzero_symmetric_structure_construction_2 n 0 0 hc unit_T_nonzero
  rw [← sym_shift_commutes, flat_instance_indexed_norm_entropy_fiber.shift_entropy_invariance F _ kernel_nonzero, hd] at h₁
  rw [h_eval_eq_11, flat_instance_indexed_norm_entropy_fiber.shift_entropy_invariance F _ (tensor_unit_T_nonzero h unit_T_nonzero), unit_tensor_unit_log F hh] at h₂
  rw [offset_by_log_cardinality, weighted_family.modified_energy_functional]
  linarith

open Classical in
theorem height_comparison_inequality_indexed_norm_entropy_fiber (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) :
    (onepoint_action (δ + h) (fun _ : Unit => weighted_family.Sub_prod fun _ : Fin (n + 1) => weighted_family.delta_family A)
        (fun i : Fin (n + 1) => weighted_family.Sub_prod fun p => if p = i then weighted_family.delta_family A else c) fun _ _ => 1).flat_energy F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (computable_pair_computable_function_closure_5_2 δ (tree_product_construction c n δ h) (weighted_family.delta_family A)).flat_energy F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have _ := hh
  have h₁ := row_entropy_bound F n (δ + h) hc hR
  have h₂ := sym_perturbation_bound F n (δ + h) !₂[0, δ] hc unit_T_nonzero 0
  rw [dist_zero_right, path_segment_nonneg_norm_equals_endpoint hδ] at h₂
  rw [offset_by_log_cardinality, sym_equals]
  refine h₁.trans ?_
  linarith [pi_bound_by_seven_indexed_norm_entropy_fiber_2 c n hR]

theorem convex_combination_height_bound (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz ≤ R) :
    (computable_pair_computable_function_closure_5_2 δ (tree_product_construction c n δ h) (c.loc_scale (h / (δ + h)))).flat_energy F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) * ((n + 1) * ((computable_pair_computable_function_closure_5_2 (δ + h) (weighted_family.delta_family A) c).flat_energy F + (δ + h) * Real.log (Fintype.card A)) +
        7 * R * Real.log (n + 1)) +
      δ / (δ + h) * (n * ((computable_pair_computable_function_closure_5_2 (δ + h) (weighted_family.delta_family A) c).flat_energy F + (δ + h) * Real.log (Fintype.card A)) +
        ((computable_pair_computable_function_closure_5_2 (δ + h) (weighted_family.delta_family A) (c.loc_scale 0)).flat_energy F + (δ + h) * Real.log (Fintype.card A))) := by
  have hl : 0 < δ + h := add_pos_of_pos_of_nonneg hδ hh
  have hs : 0 ≤ h / (δ + h) := div_nonneg hh hl.le
  have ht : 0 ≤ δ / (δ + h) := div_nonneg hδ.le hl.le
  have h₁ := sym_entropy_convexity F n (δ + h) hc hs ht (by rw [← add_div, add_comm h, div_self hl.ne'])
  have hA := (sym_entropy_upper_bound F n (δ + h) hc hR).trans (add_le_add_right (pi_bound_by_seven_indexed_norm_entropy_fiber_2 c n hR) _)
  have hB := (sym_bound F n (δ + h) (u := c.loc_scale 0) hc hc).trans_eq (add_comm ..)
  rw [div_mul_cancel₀ _ hl.ne'] at h₁
  rw [offset_by_log_cardinality, offset_by_log_cardinality, offset_by_log_cardinality, sym_equals]
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left hA hs) (mul_le_mul_of_nonneg_left hB ht))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
