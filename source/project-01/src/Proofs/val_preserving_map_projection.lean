module

public import Proofs.basis_transform_filtration
public import Proofs.evaluation_projection_bounds
import Proofs.valuation_filtration_bounds_2
import Proofs.valuation_decomposition_2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace iteration_data
theorem exists_val_preserving_map (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : ∃ F : iteration_data Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (Λ.exists_root_extending_independent_tuple (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (monotone_retraction_generator.exists_monotone_retraction_monotone_retraction_generator j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
def val_preserving_map_choice (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : iteration_data Λ M →o M.Sub Unit := (exists_val_preserving_map j s c).choose
theorem val_preserving_map_val_eq (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (x : iteration_data Λ M) : val (val_preserving_map_choice j s c x) = val x :=
  (exists_val_preserving_map j s c).choose_spec.1 x
theorem val_preserving_map_top_eq_top (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : val_preserving_map_choice j s c (⊤ : iteration_data Λ M) = ⊤ :=
  (exists_val_preserving_map j s c).choose_spec.2.1
theorem gen_shift_compatibility (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (i : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    val_preserving_map_choice j s c (gen Λ (j + i) 𝔟 h) = 𝔟.proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (Λ.exists_root_extending_independent_tuple (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (exists_val_preserving_map j s c).choose_spec.2.2 i 𝔟 h
private theorem satisfies_spec (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : monotone_retraction_generator.monotone_retraction_structure j s c (val_preserving_map_choice (Λ := Λ) j s c) :=
  ⟨val_preserving_map_val_eq j s c, gen_shift_compatibility j s c⟩
end iteration_data

namespace martingale_type_via_monotone_linear_growth
def proj_map_x (ξ : martingale_type_via_monotone_linear_growth Λ M) (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : M.F :=
  step_function_structure_entropy_decomposition_determinant.ball_map (iteration_data.val_preserving_map_choice j s c) (iteration_data.val_preserving_map_val_eq j s c) (iteration_data.val_preserving_map_top_eq_top j s c) ξ
variable (ξ η : martingale_type_via_monotone_linear_growth Λ M) (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M)
theorem proj_map_norm_preserved : (ξ.proj_map_x j s c).ad_equiv_t_scalar_action = ξ.ad_equiv_t_scalar_action := step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ _ _ ξ
theorem proj_map_val_preserved : hermitian_norm (ξ.proj_map_x j s c) = hermitian_norm ξ := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ ξ ξ).2
theorem proj_map_distance_nonexpanding : inner_product_def ξ η ≤ inner_product_def (ξ.proj_map_x j s c) (η.proj_map_x j s c) := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ ξ η).1
theorem proj_map_dist_nonexpanding : dist (ξ.proj_map_x j s c) (η.proj_map_x j s c) ≤ dist ξ η := by
  simpa [proj_map_x] using (step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ (iteration_data.val_preserving_map_val_eq j s c) (iteration_data.val_preserving_map_top_eq_top j s c)).dist_le_mul ξ η
theorem proj_map_smul (a : ℝ≥0) : proj_map_x (a • ξ) j s c = a • ξ.proj_map_x j s c := step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _ a ξ
theorem proj_map_of_embedded (y : M.F) : (const_nat_is_pred Λ y).proj_map_x j s c = c.map_gen_x.to_module_map y :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (iteration_data.satisfies_spec j s c).const_nat_is_pred _)
theorem proj_map_integrality : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (ξ.proj_map_x j s c) := fun _ => (iteration_data.satisfies_spec j s c).lift_preserves _
theorem proj_map_trivial_when_z_zero (hz : c.z = 0) : ξ.proj_map_x j s c = ξ.ef s := step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (iteration_data.satisfies_spec j s c).zero_2 hz _)
theorem proj_map_q_step_invariance : ξ.proj_map_x (j + 1) s (c.smul Λ.q) = ξ.proj_map_x j s c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (iteration_data.satisfies_spec _ s _).unique_2 (iteration_data.satisfies_spec j s c).computable_succ_computable_function_closure_5 _)
theorem proj_map_z_equiv_invariance (c' : pair_with_step_bound M) (m : ℤ) (hz : c'.z = c.z.is_unit_translation m) (hz' : c'.z' = c.z'.is_unit_translation (-m)) :
    ξ.proj_map_x j s c' = ξ.proj_map_x j s c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (iteration_data.satisfies_spec j s c').unique_2 ((iteration_data.satisfies_spec j s c).congr m hz hz') _)
theorem _root_.entropy_decomposition_determinant.matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.proj_map_bounded_element (b : step_function_structure_matrix_step_filtration_foundations M) :
    (b.martingale_from_chain Λ j).proj_map_x j s c = b.proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (Λ.exists_root_extending_independent_tuple j s)) (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero) c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => (iteration_data.satisfies_spec j s c).retraction_gen_action (b.step a) (b.deg a))
theorem gl_equivariance [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.F_gl_action_compat γ).proj_map_x j s c = ξ.proj_map_x j (γ • s) c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (iteration_data.satisfies_spec j _ c).F_gl_action_compat γ (iteration_data.satisfies_spec j s c) rfl _)
theorem basis_hom_map_commutes {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.r_log_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.r_log_bound A) (c' : pair_with_step_bound N)
    (hz : c'.z = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.cone_maps_to_cone φ hφ c.z') :
    (ξ.hom φ hφ).proj_map_x j s c' = finite_strict_complete_distance.cone_maps_to_cone φ hφ (ξ.proj_map_x j s c) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (iteration_data.satisfies_spec j s c).hom φ hφ (iteration_data.satisfies_spec j s c') hz hz' _)
theorem functional_bound_main (y : M.F) : congruence_bound s y ξ - congruence_bound s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    inner_product_def (c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.proj_map_x j s c) := (iteration_data.satisfies_spec j s c).valuation_bound_extended y ξ
theorem distance_bound_four_B (c' : pair_with_step_bound M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, bounded_orbit_point A B (c.z.step a) ∧ bounded_orbit_point A B (c.z'.step a) ∧ bounded_orbit_point A B (c'.z.step a) ∧
      bounded_orbit_point A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a : ℝ) :
    valued_lattice.discr_abs_ge_one ((ξ.proj_map_x j s c).step a) ((ξ.proj_map_x j s c').step a) ≤ 4 * finite_strict_complete_distance.r_log_bound B :=
  (iteration_data.satisfies_spec j s c).compl_pair_distance_bound (iteration_data.satisfies_spec j s c') hAB hs he _
theorem preserves_relation_under_construction {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (ξ.ef t))
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z) (hz' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z') : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (ξ.proj_map_x j s c) :=
  fun a => (iteration_data.satisfies_spec j s c).F_preserves_relation_retraction_valuation_congruence_2 hn hz hz' fun t => hξ t a
end martingale_type_via_monotone_linear_growth
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
