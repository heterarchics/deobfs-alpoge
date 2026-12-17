module
public import Proofs.pi_map_submodule_rank

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations.step_idempotent_family_filtration
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def eta_decay_rate (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem floor_bound_iff (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ eta_decay_rate δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [eta_decay_rate, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem function_is_monotone (hδ : 0 < δ) : Monotone (eta_decay_rate δ θ R) := fun a b h =>
  Int.cast_le.2 (Int.floor_mono (max_le_max le_rfl (min_le_min le_rfl (by gcongr))))

theorem absolute_value_bounded_by_R (a : ℝ) : |eta_decay_rate δ θ R a| ≤ R := by
  rw [eta_decay_rate, abs_le]
  exact ⟨by exact_mod_cast Int.le_floor.2 (by push_cast; exact le_max_left _ _),
    (Int.floor_le _).trans (max_le (by simp) (min_le_left _ _))⟩

private theorem R_leq_R_times_one_plus_abs (a : ℝ) : (R : ℝ) ≤ R * (1 + |a|) :=
  le_mul_of_one_le_right R.cast_nonneg (by linarith [abs_nonneg a])

theorem function_satisfies_property_step_idempotent_family_filtration (hδ : 0 < δ) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure (eta_decay_rate δ θ R) :=
  ⟨function_is_monotone hδ, R, fun a => (absolute_value_bounded_by_R a).trans (R_leq_R_times_one_plus_abs a)⟩

theorem negated_reflection_satisfies_property (hδ : 0 < δ) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a => -eta_decay_rate δ θ R (-a) :=
  ⟨((function_is_monotone hδ).comp_antitone monotone_id.neg).neg, R,
    fun a => by rw [abs_neg]; exact (absolute_value_bounded_by_R _).trans (R_leq_R_times_one_plus_abs a)⟩

theorem composition_evaluation_formula {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    step_function_structure_entropy_decomposition_determinant.comp (eta_decay_rate δ θ R) (function_satisfies_property_step_idempotent_family_filtration hδ) n = trunc_id_of_bounded R ((δ⁻¹ • n).translate_step θ) := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  have key b : a ≤ eta_decay_rate δ θ R b ↔ _ := Int.ceil_le.symm.trans (Int.cast_le.symm.trans (floor_bound_iff hδ))
  simp [step_function_structure_entropy_decomposition_determinant.comp_step_formula, trunc_id_of_bounded, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate,
    step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (inv_ne_zero (NNReal.coe_pos.1 hδ).ne'), div_inv_eq_mul]
  norm_cast
  split_ifs with h₁ h₂
  · exact top_le_iff.1 (n.top.symm.le.trans (iSup_le fun b =>
      le_biSup n.step ((key b).2 (.inl h₁))))
  · exact le_antisymm (iSup₂_le fun b hb => n.anti (((key b).1 hb).resolve_left h₁).2)
      (le_biSup n.step ((key ((⌈a⌉ - θ) * δ)).2 (.inr ⟨h₂, le_rfl⟩)))
  · exact iSup₂_eq_bot.2 fun b hb => (h₂ (((key b).1 hb).resolve_left h₁).1).elim

theorem step_supremum_identity (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (step_function_structure_entropy_decomposition_determinant.comp _ (negated_reflection_satisfies_property (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  refine iSup_congr fun b => iSup_congr_Prop ?_ fun _ => rfl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, eta_decay_rate δ θ R (-b) = k := ⟨_, rfl⟩
  have h := floor_bound_iff (θ := θ) (R := R) hδ (m := m) (a := -b)
  rw [or_iff_right (by omega), and_iff_right high] at h
  simp only [Set.mem_ofPred_eq, gt_iff_lt]
  rw [neg_lt, ← not_le, ← h, not_le, hk]
  norm_cast
  omega

end matrix_step_filtration_foundations.step_idempotent_family_filtration
end entropy_decomposition_determinant
