module

public import Proofs.energy_state_construction
public import Proofs.shifted_convolution_exponent
import Proofs.loc_indicator_split

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
open symmetric_structure_construction
set_option linter.unusedSectionVars false

variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (c : weighted_family A) (n : ℕ)
  {δ h R : ℝ}

theorem approx_error_bound_indexed_norm_entropy_fiber (hδ : 0 ≤ δ) (hh : 0 ≤ h) : (tree_product_construction c n δ h).max_distance ≤ δ + h + c.max_distance := by
  have : 0 ≤ c.max_distance := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun v => ?_) (by linarith)
  rcases v with (_ | _) | ⟨p, v⟩
  iterate 2 (simp [tree_product_construction, norm_dirac_nonneg hh]; linarith)
  · have : ‖c.d v‖ ≤ c.max_distance := le_ciSup (f := fun v => ‖c.d v‖) (Finite.bddAbove_range _) v
    have := norm_sub_le (c.d v) !₂[0, δ]
    simp [tree_product_construction, norm_dirac_nonneg hδ] at *; linarith

theorem approx_nonzero_transform (hc : ∃ ω, c.T ω ≠ 0) {u : weighted_family A} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (pair_height_add s (tree_product_construction c n δ h) u).T ≠ 0 :=
  sym_T_nonzero_symmetric_structure_construction_2 n 0 0 hc hu

private theorem pi_bound_by_seven_indexed_norm_entropy_fiber_3 (hR : c.max_distance ≤ R) :
    Real.pi * R * Real.log (n + 1) ≤ 7 * R * Real.log (n + 1) := by
  have := (Real.iSup_nonneg fun _ => norm_nonneg _).trans hR
  have := Real.log_nonneg (x := n + 1) (by simp)
  gcongr
  linarith [Real.pi_le_four]

theorem complexity_bound_indexed_norm_entropy_fiber (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (tree_product_construction c n δ h).power_param F ≤ h * Real.log (n + 1) + h * Real.log (Fintype.card A) +
      n * ((pair_height_add (δ + h) (weighted_family.pair_bounded A) c).int_to_real_add_hom F + (δ + h) * Real.log (Fintype.card A)) := by
  have hu : ∃ ω, ((weighted_family.pair_bounded A).shift !₂[0, δ]).T ω ≠ 0 := unit_T_nonzero_exists
  have h1 := flat_instance_indexed_norm_entropy_fiber.integral_shift_invariant F (property_analytic_covering 0 (tree_product_construction c n δ h) _) (sym_T_nonzero_symmetric_structure_construction_2 n 0 0 hc unit_T_nonzero_exists) !₂[0, δ]
  have h2 := sym_perturbation_bound F n (δ + h) !₂[0, δ + h] hc hu !₂[0, δ]
  have h3 := sym_bound F n (δ + h) hc hu
  rw [sym_shift_commutes] at h1
  rw [dist_eq_norm, show (!₂[0, δ + h] : grid_pair) - !₂[0, δ] = !₂[0, h] by
    ext i; fin_cases i <;> simp, norm_dirac_nonneg hh] at h2
  rw [show property_analytic_covering (δ + h) (weighted_family.pair_bounded A) ((weighted_family.pair_bounded A).shift !₂[0, δ]) =
      (property_analytic_covering h (weighted_family.pair_bounded A) (weighted_family.pair_bounded A)).shift !₂[0, δ] from config_congruence (property_analytic_covering h _ _) (by
        funext v; rcases v with v | v <;> ext i <;> fin_cases i <;>
          simp [property_analytic_covering, opaque_ext_implies_bound, weighted_family.pair_bounded, weighted_family.shift, Sum.elim, add_comm]) rfl rfl,
    flat_instance_indexed_norm_entropy_fiber.integral_shift_invariant F _ (tensor_product_T_nonzero h unit_T_nonzero_exists), entropy_of_uniform_eq_log_card F hh, ← entropy_shift_by_card_log] at h3
  unfold weighted_family.power_param
  linarith [entropy_shift_by_card_log F 0 (tree_product_construction c n δ h) (weighted_family.pair_bounded A)]

open Classical in
theorem recursive_complexity_inequality (hδ : 0 ≤ δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.max_distance ≤ R) :
    (onepoint_action (δ + h) (fun _ : Unit => weighted_family.iInf_mem_x fun _ : Fin (n + 1) => weighted_family.pair_bounded A)
        (fun i : Fin (n + 1) => weighted_family.iInf_mem_x fun p => if p = i then weighted_family.pair_bounded A else c)
        fun _ _ => 1).int_to_real_add_hom F +
      (δ + h) * (n + 1) * Real.log (Fintype.card A) ≤
    (pair_height_add δ (tree_product_construction c n δ h) (weighted_family.pair_bounded A)).int_to_real_add_hom F + δ * Real.log (Fintype.card A) +
      (δ + 7 * R) * Real.log (n + 1) := by
  have h2 := sym_perturbation_bound F n (δ + h) !₂[0, δ] hc unit_T_nonzero_exists 0
  rw [dist_zero_right, norm_dirac_nonneg hδ] at h2
  rw [entropy_shift_by_card_log, sym_equals]
  linarith [row_weight_log_bound F n (δ + h) hc hR, pi_bound_by_seven_indexed_norm_entropy_fiber_3 c n hR]

theorem convex_combination_complexity_bound (hδ : 0 < δ) (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) (hR : c.max_distance ≤ R) :
    (pair_height_add δ (tree_product_construction c n δ h) (c.scaling (h / (δ + h)))).int_to_real_add_hom F + δ * Real.log (Fintype.card A) ≤
      h / (δ + h) *
          ((n + 1) * ((pair_height_add (δ + h) (weighted_family.pair_bounded A) c).int_to_real_add_hom F + (δ + h) * Real.log (Fintype.card A)) +
            7 * R * Real.log (n + 1)) +
      δ / (δ + h) *
          (n * ((pair_height_add (δ + h) (weighted_family.pair_bounded A) c).int_to_real_add_hom F + (δ + h) * Real.log (Fintype.card A)) +
            ((pair_height_add (δ + h) (weighted_family.pair_bounded A) (c.scaling 0)).int_to_real_add_hom F +
              (δ + h) * Real.log (Fintype.card A))) := by
  have hl : δ + h ≠ 0 := by linarith
  have hs : 0 ≤ h / (δ + h) := by positivity
  have ht : 0 ≤ δ / (δ + h) := by positivity
  have h2 := sym_entropy_convexity F n (δ + h) hc hs ht (by field_simp <;> ring)
  rw [show δ / (δ + h) * (δ + h) = δ by field_simp] at h2
  simp only [entropy_shift_by_card_log, sym_equals]
  linarith [mul_le_mul_of_nonneg_left (pi_bound_by_seven_indexed_norm_entropy_fiber_3 c n hR) hs,
    mul_le_mul_of_nonneg_left (sym_entropy_upper_bound F n (δ + h) hc hR) hs,
    mul_le_mul_of_nonneg_left (sym_bound F n (δ + h) hc (u := c.scaling 0) hc) ht]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
