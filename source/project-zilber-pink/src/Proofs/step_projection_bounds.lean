module
public import Proofs.canonical_pair_filter_map
public import Proofs.submodule_seminorm_lattice
import Proofs.step_function_convolution_3

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace step_data_invariance_submodule
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section Cells
variable {c : pair_with_step_bound M} {π : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}

theorem step_projection_bound (g_S_bound : ∀ m, Sub.sub_map_by_endomorphism (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) (n : ℕ) (m : ℤ) :
    Sub.sub_map_by_endomorphism (π m) ⊤ ≤ ((n : ℝ≥0) • c.z).step (n * m) := by
  rw [g_S_bound]; refine inf_le_left.trans ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (by exact_mod_cast hn), NNReal.coe_natCast, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

theorem scaled_step_orthogonality (multidim_character_sum : ∀ m m', m ≠ m' → π m * π m' = 0)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.sub_map_by_endomorphism (π i) ⊤) (n : ℕ) {m : ℤ} {b : ℝ} (hb : n * m < b) :
    (((n : ℝ≥0) • c.z).step b).sub_map_by_endomorphism (π m) = ⊥ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul] at hb
    simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, not_le.2 hb, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_map_bot_is_bot]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hle : ((n : ℝ≥0) • c.z).step b ≤ c.z.step (m + 1 : ℤ) := by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (by exact_mod_cast hn), NNReal.coe_natCast, c.int.1]
    exact c.z.anti (Int.cast_le.2 (Int.lt_ceil.2 ((lt_div_iff₀ hn').2 (by linarith))))
  refine le_bot_iff.1 ((Sub.gc_map_comap_algEndo _).le_iff_le.2 (hle.trans ?_))
  rw [steps]; refine iSup₂_le fun i hi => (Sub.gc_map_comap_algEndo _).le_iff_le.1 ?_
  rw [← Sub.sub_map_by_endomorphism_mul, multidim_character_sum m i (by omega), Sub.sub_map_by_endomorphism_zero]

theorem step_shift_comparison (multidim_character_sum : ∀ m m', m ≠ m' → π m * π m' = 0)
    (total : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1)
    (steps : ∀ m : ℤ, c.z.step m = ⨆ i ≥ m, Sub.sub_map_by_endomorphism (π i) ⊤) {x y : M.F} {n : ℕ}
    (h : ∀ (m : ℤ) a, (x.step a).sub_map_by_endomorphism (π m) ≤ y.step (a + n * m)) (a b : ℝ) :
    x.step a ⊓ ((n : ℝ≥0) • c.z).step b ≤ y.step (a + b) := by
  refine (Sub.sub_map_by_endomorphism_one _).symm.le.trans (total ▸ seminorm_finset_sum_le fun m _ => ?_)
  by_cases hm : (n : ℝ) * m < b
  · exact ((Sub.gc_map_comap_algEndo _).monotone_l inf_le_right).trans
      ((scaled_step_orthogonality multidim_character_sum steps n hm).le.trans bot_le)
  · exact ((Sub.gc_map_comap_algEndo _).monotone_l inf_le_left).trans ((h m a).trans (y.anti (by linarith)))

theorem shifted_step_projection_bound_step_data_invariance_submodule_3 (g_S_bound : ∀ m, Sub.sub_map_by_endomorphism (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) {x : M.F}
    (keep : ∀ a m, (x.step a).sub_map_by_endomorphism (π m) ≤ x.step a) (n : ℕ) (m : ℤ) (a : ℝ) :
    ((x.translate_step (n * m : ℤ)).step a).sub_map_by_endomorphism (π m) ≤ (x ⊞₂ (n : ℝ≥0) • c.z).step a := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
  refine (le_inf (keep _ m) (((Sub.gc_map_comap_algEndo _).monotone_l le_top).trans (step_projection_bound g_S_bound n m))).trans ?_
  convert step_function_structure_entropy_decomposition_determinant.step_inf_le_join_step x _ (a - ((n * m : ℤ) : ℝ)) (n * m) using 2; push_cast; ring
end Cells
end step_data_invariance_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
