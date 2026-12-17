module
public import Proofs.tensor_galois_repr_matrix

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem galois_action_preserves_top (σ : L ≃ₐ[ℚ] L) : h.p_adic_main_theorem σ Unit ⊤ = ⊤ := by
  refine le_antisymm le_top ?_
  calc (⊤ : h.W.M.Sub Unit) = h.p_adic_main_theorem (σ * σ⁻¹) Unit ⊤ := by rw [mul_inv_cancel, h.galois_submodule_action_identity]
    _ = h.p_adic_main_theorem σ Unit (h.p_adic_main_theorem σ⁻¹ Unit ⊤) := h.galois_submodule_action_mul _ _ _
    _ ≤ h.p_adic_main_theorem σ Unit ⊤ := h.galois_submodule_action_monotone σ le_top

def galois_action_on_W (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : h.W.M.F :=
  step_function_structure_entropy_decomposition_determinant.map_step_function ⟨h.p_adic_main_theorem σ Unit, fun _ _ hS => h.galois_submodule_action_monotone σ hS⟩ (fun S => h.galois_submodule_action_dim_preserved σ S) (h.galois_action_preserves_top σ) y

theorem galois_commutes_with_step (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) (a : ℝ) : (h.galois_action_on_W σ y).step a = h.p_adic_main_theorem σ Unit (y.step a) :=
  step_function_structure_entropy_decomposition_determinant.map_step_eq_apply _ _ _ y a

theorem galois_action_preserves_distance (σ : L ≃ₐ[ℚ] L) (y z : h.W.M.F) : dist (h.galois_action_on_W σ y) (h.galois_action_on_W σ z) = dist y z :=
  (step_function_structure_entropy_decomposition_determinant.map_is_isometry_orthogonal_pair_lattice_steps (L := h.W.M.Sub Unit) ⟨h.p_adic_main_theorem σ Unit, fun _ _ hS => h.galois_submodule_action_monotone σ hS⟩
    (fun S => h.galois_submodule_action_dim_preserved σ S) (h.galois_action_preserves_top σ) (fun a b => h.galois_submodule_action_inf σ a b)).dist_eq y z

theorem galois_action_preserves_valuation_and_zero (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : (h.galois_action_on_W σ y).step_mean = y.step_mean ∧ h.galois_action_on_W σ 0 = 0 := by
  refine ⟨?_, step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps _ _ _⟩
  have hip := step_function_structure_entropy_decomposition_determinant.inner_eq_under_map (L := h.W.M.Sub Unit) ⟨h.p_adic_main_theorem σ Unit, fun _ _ hS => h.galois_submodule_action_monotone σ hS⟩
    (fun S => h.galois_submodule_action_dim_preserved σ S) (h.galois_action_preserves_top σ) (fun a b => h.galois_submodule_action_inf σ a b) (step_function_structure_entropy_decomposition_determinant.lift_equiv ⊤) y
  rw [step_function_structure_entropy_decomposition_determinant.f_preserves_step] at hip
  have ht : ((⟨h.p_adic_main_theorem σ Unit, fun _ _ hS => h.galois_submodule_action_monotone σ hS⟩ : h.W.M.Sub Unit →o h.W.M.Sub Unit) ⊤) = ⊤ :=
    h.galois_action_preserves_top σ
  rw [ht] at hip
  rw [← step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, ← step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm]
  exact hip

theorem galois_action_is_group_action (σ τ : L ≃ₐ[ℚ] L) (y : h.W.M.F) :
    h.galois_action_on_W (σ * τ) y = h.galois_action_on_W σ (h.galois_action_on_W τ y) ∧ h.galois_action_on_W 1 y = y := by
  refine ⟨step_function_structure_entropy_decomposition_determinant.ext ?_, step_function_structure_entropy_decomposition_determinant.ext ?_⟩ <;> funext a
  · rw [h.galois_commutes_with_step, h.galois_commutes_with_step, h.galois_commutes_with_step, h.galois_submodule_action_mul]
  · rw [h.galois_commutes_with_step, h.galois_submodule_action_identity]

theorem galois_action_commutes_with_scalar (σ : L ≃ₐ[ℚ] L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) : h.galois_action_on_W σ (g • y) = g • h.galois_action_on_W σ y := by
  refine step_function_structure_entropy_decomposition_determinant.ext ?_
  funext a
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, h.galois_commutes_with_step, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action,
    h.galois_commutes_with_step, h.galois_submodule_action_commutes_group_action]

end Ext

end additive_combinatorics_sieve.Field
