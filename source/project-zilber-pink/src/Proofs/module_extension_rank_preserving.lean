module
public import Proofs.vojta_integral_functional
public import Proofs.matrix_map_height_identities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace Ext.field_ext_module_map
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem card_D_pos : 0 < Fintype.card h.D := by
  rw [← Module.finrank_eq_card_basis h.b]
  exact Module.finrank_pos

theorem ext_preserves_dim (U : h.A.M.Sub Unit) : finite_strict_complete_distance.theta_log_map (h.ext Unit U) = finite_strict_complete_distance.theta_log_map U := by
  have h1 := h.log_cubed_map (h.ext Unit U)
  rw [h.poly_eq_of_sum_type, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast card_D_pos h
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem ext_top_is_top : h.ext Unit ⊤ = ⊤ := by
  apply h.e_inj Unit
  rw [h.poly_eq_of_sum_type, map_top]
  simp

theorem ext_inf_eq_inf (U V : h.A.M.Sub Unit) : h.ext Unit (U ⊓ V) = h.ext Unit U ⊓ h.ext Unit V := by
  apply h.e_inj Unit
  rw [map_inf (h.e Unit), h.poly_eq_of_sum_type, h.poly_eq_of_sum_type, h.poly_eq_of_sum_type]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.pi_inf_distrib _ _)

def module_extension_map (y : h.A.M.F) : h.W.M.F :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (h.ext Unit) (fun U => ext_preserves_dim h U) (ext_top_is_top h) y

theorem F_as_step_function (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.exact_normal_structure) : h.W.F x = module_extension_map h (h.A.F x) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by simp [module_extension_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, h.step_agree x a hx])

theorem field_ext_w_commutes_with_scaling (y : h.A.M.F) {δ θ : ℝ} (hδ : 0 < δ) :
    module_extension_map h (y.quantize_step δ θ hδ) = (module_extension_map h y).quantize_step δ θ hδ :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => by simp [module_extension_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq])

theorem field_ext_w_commutes_with_norm (y : h.A.M.F) (a : ℝ≥0) : module_extension_map h (y.is_rat_trunc a) = (module_extension_map h y).is_rat_trunc a :=
  step_function_structure_entropy_decomposition_determinant.f_commutes_with _ _ _ a y

theorem embedding_preserves_condition {y : h.A.M.F} (hy : h.A.finite_step_range_condition y) : h.finite_step_range_condition (module_extension_map h y) := by
  refine ⟨?_, fun a => ?_⟩
  · have : Set.range (module_extension_map h y).step = (h.ext Unit) '' Set.range y.step := by
      ext U; simp [module_extension_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
    rw [this]; exact hy.1.image _
  · simp only [module_extension_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
    exact h.ext_free_implies_free _ (hy.2 a)

theorem field_ext_w_degree_formula {y : h.A.M.F} (hy : h.A.finite_step_range_condition y) : h.conductor_sum (module_extension_map h y) = h.deg.D y := by
  simp only [Ext.conductor_sum, entropy_structure.D, module_extension_map, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => h.height_extension_submodule _ (hy.2 a))

theorem field_ext_w_preserves (y : h.A.M.F) : p_adic_norm_formula (module_extension_map h y) = p_adic_norm_formula y := by
  have h0 : module_extension_map h 0 = 0 := step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps _ _ _
  unfold p_adic_norm_formula
  rw [← h0]
  exact (step_function_structure_entropy_decomposition_determinant.map_is_isometry_orthogonal_pair_lattice_steps _ _ _ (ext_inf_eq_inf h)).dist_eq y 0

end Ext.field_ext_module_map

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

open Ext.field_ext_module_map in
theorem field_ext_combined_integrality_degree (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.exact_normal_structure) {δ θ : ℝ} (hδ : 0 < δ) (a : ℝ≥0) :
    (h.finite_step_range_condition (((h.W.F x).quantize_step δ θ hδ).is_rat_trunc a) ↔ h.A.finite_step_range_condition (((h.A.F x).quantize_step δ θ hδ).is_rat_trunc a)) ∧
      h.conductor_sum (((h.W.F x).quantize_step δ θ hδ).is_rat_trunc a) = h.deg.D (((h.A.F x).quantize_step δ θ hδ).is_rat_trunc a) := by
  have hA := (h.f_prime_additive.ring_component_def x δ θ hδ a hx).1
  have hE : ((h.W.F x).quantize_step δ θ hδ).is_rat_trunc a = module_extension_map h.toExt (((h.A.F x).quantize_step δ θ hδ).is_rat_trunc a) := by
    rw [F_as_step_function h.toExt x hx, field_ext_w_commutes_with_norm, field_ext_w_commutes_with_scaling]
  rw [hE]
  exact ⟨⟨fun _ => hA, fun _ => embedding_preserves_condition h.toExt hA⟩, field_ext_w_degree_formula h.toExt hA⟩

open Ext.field_ext_module_map in
theorem F_d_equals_f0 (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.exact_normal_structure) : p_adic_norm_formula (h.W.F x) = p_adic_norm_formula (h.A.F x) := by
  rw [F_as_step_function h.toExt x hx, field_ext_w_preserves]

theorem field_eventual_property : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.filtered_vector_height_bound supported_by_K_only := by
  refine ⟨2000, fun supported_by_K_only hc x δ θ hδ a hx => ?_⟩
  obtain ⟨hiff, h_approx_bound_22⟩ := h.field_ext_combined_integrality_degree x hx hδ a
  obtain ⟨hA, hD⟩ := h.f_prime_additive.ring_component_def x δ θ hδ a hx
  refine ⟨hiff.2 hA, ?_⟩
  rw [h_approx_bound_22, h.F_d_equals_f0 x hx]
  have hn : 0 ≤ p_adic_norm_formula (h.A.F x) + δ := add_nonneg (norm_nonneg_normed_cone_structure_3 _) hδ.le
  exact hD.trans (mul_le_mul_of_nonneg_right hc hn)

end masking_structure

end additive_combinatorics_sieve.Field
