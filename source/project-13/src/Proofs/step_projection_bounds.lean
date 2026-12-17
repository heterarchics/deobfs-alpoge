module

public import Proofs.canonical_pair_filter_map
public import Proofs.submodule_map_lattice
import Proofs.step_function_infimum

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace step_data_invariance_submodule
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Cells
variable {c : pair_with_step_bound M} {π : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}

theorem step_decomposition_bound (mapped_sub : ∀ m, Sub.map_algEndo (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.map_algEndo (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  · rw [mapped_sub, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
    exact inf_le_left

theorem step_projection_vanishes (greedy_orthogonal_outside : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.map_algEndo (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).map_algEndo (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.cast_zero, normed_smul_metric_space.zero_smul', step_function_structure_entropy_decomposition_determinant.ultrametric_quotient_zero_mk, step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt (by simpa using hb), Sub.sub_map_bot_submodule_lattice_operations_2]
  · have lt : m < ⌈b / n⌉ := Int.lt_ceil.2 ((lt_div_iff₀' (Nat.cast_pos.2 hn.bot_lt)).2 hb)
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (Nat.cast_ne_zero.2 hn), NNReal.coe_natCast, c.int.1, steps, finite_strict_complete_distance.sub_map_iSup]
    refine iSup_eq_bot.2 fun i => ?_
    rw [finite_strict_complete_distance.sub_map_iSup]
    exact iSup_eq_bot.2 fun hi => by rw [← map_algEndo_mul, greedy_orthogonal_outside m i (lt.trans_le hi).ne, map_algEndo_zero]

theorem step_intersection_bound (greedy_orthogonal_outside : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.map_algEndo (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).map_algEndo (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  rw [← map_algEndo_one (x.step a ⊓ _), ← total]
  refine sub_map_finset_sum_le fun m _ => ?_
  rcases le_or_gt b (n * m) with hb | hb
  · exact (sub_map_le_of_le _ inf_le_left).trans ((h m a).trans (y.anti (add_le_add_right hb a)))
  · exact (sub_map_le_of_le _ inf_le_right).trans ((step_projection_vanishes greedy_orthogonal_outside steps n hb).trans_le bot_le)

theorem shifted_step_projection_bound_step_data_invariance_submodule_2 (mapped_sub : ∀ m, Sub.map_algEndo (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).map_algEndo (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.is_unit_translation (n * m : ℤ)).step a).map_algEndo (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  have box := step_function_structure_entropy_decomposition_determinant.step_infimum_bounded_by_sum_step x ((n : ℝ≥0) • c.z) (a - n * m) (n * m)
  rw [sub_add_cancel] at box
  rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, Int.cast_mul, Int.cast_natCast]
  exact (le_inf (keep _ m) ((sub_map_le_of_le _ le_top).trans (step_decomposition_bound mapped_sub n m))).trans box
end Cells

end step_data_invariance_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
