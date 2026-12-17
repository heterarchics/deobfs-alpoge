module

public import Proofs.basis_transform_filtration
public import Proofs.evaluation_projection_bounds
import Proofs.valuation_filtration_bounds
import Proofs.valuation_decomposition

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace type_c
theorem exists_val_preserving_map (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : ∃ F : type_c Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (Λ.tensor_decomposition_full (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (monotone_retraction_generator.exists_monotone_retraction_monotone_retraction_generator j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
def val_preserving_map_choice (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : type_c Λ M →o M.Sub Unit := (exists_val_preserving_map j s c).choose
theorem val_preserving_map_val_eq (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (x : type_c Λ M) : val (val_preserving_map_choice j s c x) = val x :=
  (exists_val_preserving_map j s c).choose_spec.1 x
theorem val_preserving_map_top_eq_top (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : val_preserving_map_choice j s c (⊤ : type_c Λ M) = ⊤ :=
  (exists_val_preserving_map j s c).choose_spec.2.1
theorem gen_shift_compatibility (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (i : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    val_preserving_map_choice j s c (gen Λ (j + i) 𝔟 h) = 𝔟.proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (Λ.tensor_decomposition_full (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (exists_val_preserving_map j s c).choose_spec.2.2 i 𝔟 h
private theorem satisfies_spec (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : monotone_retraction_generator.monotone_retraction_structure j s c (val_preserving_map_choice (Λ := Λ) j s c) :=
  ⟨val_preserving_map_val_eq j s c, gen_shift_compatibility j s c⟩
end type_c

namespace transcendental_extension_transcendental_valuation_approximation_2
def proj_map_x (ξ : transcendental_extension_transcendental_valuation_approximation_2 Λ M) (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : M.F :=
  step_function_structure_entropy_decomposition_determinant.ball_map (type_c.val_preserving_map_choice j s c) (type_c.val_preserving_map_val_eq j s c) (type_c.val_preserving_map_top_eq_top j s c) ξ
variable (ξ η : transcendental_extension_transcendental_valuation_approximation_2 Λ M) (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M)
theorem proj_map_norm_preserved : (ξ.proj_map_x j s c).C_measure_equals = ξ.C_measure_equals := step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ _ _ ξ
theorem proj_map_val_preserved : norm_from_origin (ξ.proj_map_x j s c) = norm_from_origin ξ := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ ξ ξ).2
theorem proj_map_distance_nonexpanding : inner_product_form ξ η ≤ inner_product_form (ξ.proj_map_x j s c) (η.proj_map_x j s c) := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ ξ η).1
theorem proj_map_dist_nonexpanding : dist (ξ.proj_map_x j s c) (η.proj_map_x j s c) ≤ dist ξ η := by
  simpa [proj_map_x] using (step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ (type_c.val_preserving_map_val_eq j s c) (type_c.val_preserving_map_top_eq_top j s c)).dist_le_mul ξ η
theorem proj_map_smul (a : ℝ≥0) : proj_map_x (a • ξ) j s c = a • ξ.proj_map_x j s c := step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _ a ξ
theorem proj_map_of_embedded (y : M.F) : (card_le_pow_self Λ y).proj_map_x j s c = c.map_gen_x.to_module_map y :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (type_c.satisfies_spec j s c).card_le_pow_self _)
theorem proj_map_integrality : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels c.z c.z' (ξ.proj_map_x j s c) := fun _ => (type_c.satisfies_spec j s c).step_bound_transfer _
theorem proj_map_trivial_when_z_zero (hz : c.z = 0) : ξ.proj_map_x j s c = ξ.support_pair s := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (type_c.satisfies_spec j s c).zero_2 hz _)
theorem proj_map_q_step_invariance : ξ.proj_map_x (j + 1) s (c.smul Λ.q) = ξ.proj_map_x j s c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (type_c.satisfies_spec _ s _).unique_2 (type_c.satisfies_spec j s c).le_pow_add_one _)
theorem proj_map_z_equiv_invariance (c' : pair_with_step_bound M) (m : ℤ) (hz : c'.z = c.z.bounded_shift m) (hz' : c'.z' = c.z'.bounded_shift (-m)) :
    ξ.proj_map_x j s c' = ξ.proj_map_x j s c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (type_c.satisfies_spec j s c').unique_2 ((type_c.satisfies_spec j s c).congr m hz hz') _)
theorem _root_.entropy_decomposition_determinant.matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.proj_map_bounded_element (b : step_function_structure_matrix_step_filtration_foundations M) :
    (b.martingale_from_chain Λ j).proj_map_x j s c = b.proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (Λ.tensor_decomposition_full j s)) (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero) c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (type_c.satisfies_spec j s c).retraction_gen_action (b.step a) (b.deg a))
theorem gl_equivariance [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.F_gl_action_compat γ).proj_map_x j s c = ξ.proj_map_x j (γ • s) c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (type_c.satisfies_spec j _ c).F_gl_action_compat γ (type_c.satisfies_spec j s c) rfl _)
theorem basis_hom_map_commutes {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (c' : pair_with_step_bound N)
    (hz : c'.z = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z') :
    (ξ.hom φ hφ).proj_map_x j s c' = finite_strict_complete_distance.cone_maps_to_cone φ hφ (ξ.proj_map_x j s c) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (type_c.satisfies_spec j s c).hom φ hφ (type_c.satisfies_spec j s c') hz hz' _)
theorem functional_bound_main (y : M.F) : lipschitz_extension s y ξ - lipschitz_extension s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    inner_product_form (c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.proj_map_x j s c) := (type_c.satisfies_spec j s c).valuation_bound_extended y ξ
theorem distance_bound_four_B (c' : pair_with_step_bound M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, displacement_control_property A B (c.z.step a) ∧ displacement_control_property A B (c.z'.step a) ∧ displacement_control_property A B (c'.z.step a) ∧
      displacement_control_property A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a : ℝ) :
    valued_lattice.join_meet_val_diff ((ξ.proj_map_x j s c).step a) ((ξ.proj_map_x j s c').step a) ≤ 4 * finite_strict_complete_distance.log_cubed_bound B :=
  (type_c.satisfies_spec j s c).compl_pair_distance_bound (type_c.satisfies_spec j s c') hAB hs he _
theorem preserves_relation_under_construction {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (ξ.support_pair t))
    (hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' c.z) (hz' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' c.z') : step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (ξ.proj_map_x j s c) :=
  fun a => (type_c.satisfies_spec j s c).F_preserves_relation_retraction_valuation_congruence_2 hn hz hz' fun t => hξ t a
end transcendental_extension_transcendental_valuation_approximation_2
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
