module

public import Proofs.pi_submodule_lattice

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations.step_idempotent_family_filtration
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def digit_weight (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem floor_bound_iff (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ digit_weight δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [digit_weight, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem floor_clip_monotone (hδ : 0 < δ) : Monotone (digit_weight δ θ R) := fun a b h => by
  unfold digit_weight
  gcongr

theorem floor_clip_bounded (a : ℝ) : |digit_weight δ θ R a| ≤ R := by
  have hR : (-R : ℝ) ≤ R := neg_le_self R.cast_nonneg
  refine abs_le.2 ⟨?_, (Int.floor_le _).trans (max_le hR (min_le_left _ _))⟩
  have : -(R : ℤ) ≤ ⌊max (-R : ℝ) (min R (a / δ + θ))⌋ := Int.le_floor.2 (by push_cast; exact le_max_left _ _)
  rw [digit_weight]
  exact_mod_cast this

theorem floor_clip_is_step_function (hδ : 0 < δ) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure (digit_weight δ θ R) :=
  ⟨floor_clip_monotone hδ, R, fun a => (floor_clip_bounded a).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem neg_floor_clip_is_step_function (hδ : 0 < δ) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a => -digit_weight δ θ R (-a) :=
  ⟨fun _ _ h => neg_le_neg (floor_clip_monotone hδ (neg_le_neg h)), R, fun a => by
    rw [abs_neg]
    exact (floor_clip_bounded _).trans (le_mul_of_one_le_right R.cast_nonneg (by simp))⟩

theorem comp_floor_clip_eq_scaled {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    step_function_structure_entropy_decomposition_determinant.comp (digit_weight δ θ R) (floor_clip_is_step_function hδ) n = step_function_truncate R ((δ⁻¹ • n).is_unit_translation θ) := by
  ext1
  funext a
  have ceil : ∀ b, a ≤ digit_weight δ θ R b ↔ ((⌈a⌉ : ℤ) : ℝ) ≤ digit_weight δ θ R b := fun b => by
    rw [digit_weight, Int.cast_le, Int.ceil_le]
  have ne : δ⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_pos.1 hδ).ne'
  simp only [step_function_structure_entropy_decomposition_determinant.comp_step_formula, step_function_truncate, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div ne, sub_zero,
    div_one, one_mul, zero_add, Set.mem_ofPred_eq, ceil, floor_bound_iff hδ, NNReal.coe_natCast, NNReal.coe_inv,
    div_inv_eq_mul]
  norm_cast
  split_ifs with low high
  · simp only [low, true_or, iSup_pos, n.top]
  · simp only [low, high, false_or, true_and]
    exact le_antisymm (iSup₂_le fun _ hb => n.anti hb) (le_iSup₂_of_le _ le_rfl le_rfl)
  · simp only [low, high, false_and, or_false, iSup_false, iSup_bot]

theorem step_of_neg_floor_clip (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (step_function_structure_entropy_decomposition_determinant.comp _ (neg_floor_clip_is_step_function (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have cut : ∀ b : ℝ, 1 - (m : ℝ) ≤ -digit_weight δ θ R (-b) ↔ b > -((m - θ) * δ) := fun b => by
    have lt : 1 - (m : ℝ) ≤ -digit_weight δ θ R (-b) ↔ ¬ m ≤ digit_weight δ θ R (-b) := by
      rw [digit_weight]
      norm_cast
      omega
    rw [lt, floor_bound_iff hδ, or_iff_right low.not_ge, and_iff_right high, not_le, gt_iff_lt, neg_lt]
  simp only [step_function_structure_entropy_decomposition_determinant.comp_step_formula, Set.mem_ofPred_eq, cut]

end matrix_step_filtration_foundations.step_idempotent_family_filtration
end entropy_decomposition_determinant
