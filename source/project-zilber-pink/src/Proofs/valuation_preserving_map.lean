module

public import Proofs.submodule_filtration_basis
public import Proofs.martingale_eval_projection
import Proofs.lattice_distance_bounds_2
import Proofs.meet_join_subadditivity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace transfer_structure_embedding_tower_proportionality
theorem exists_order_hom_extending_gen (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) :
    ∃ F : transfer_structure_embedding_tower_proportionality Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧ F ⊤ = ⊤ ∧
      ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.proj_map_x (one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (monotone_retraction_generator.exists_monotone_map j s c).imp fun _ hF => ⟨hF.val, hF.top, hF.gen⟩
def val_preserving_map_choice (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : transfer_structure_embedding_tower_proportionality Λ M →o M.Sub Unit := (exists_order_hom_extending_gen j s c).choose
theorem val_of_eq_val (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (x : transfer_structure_embedding_tower_proportionality Λ M) :
    val (val_preserving_map_choice j s c x) = val x :=
  (exists_order_hom_extending_gen j s c).choose_spec.1 x
theorem val_preserving_map_top_eq_top (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : val_preserving_map_choice j s c (⊤ : transfer_structure_embedding_tower_proportionality Λ M) = ⊤ :=
  (exists_order_hom_extending_gen j s c).choose_spec.2.1
theorem gen_shift_compatibility (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) (i : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) :
    val_preserving_map_choice j s c (gen Λ (j + i) 𝔟 h) = 𝔟.proj_map_x (one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (exists_order_hom_extending_gen j s c).choose_spec.2.2 i 𝔟 h
private theorem satisfies_complete_lattice_valuation_rank (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) :
    monotone_retraction_generator.monotone_retraction_structure j s c (val_preserving_map_choice (Λ := Λ) j s c) :=
  ⟨val_of_eq_val j s c, gen_shift_compatibility j s c⟩
end transfer_structure_embedding_tower_proportionality

namespace martingale_type_via_monotone_linear_growth
def proj_map_x (ξ : martingale_type_via_monotone_linear_growth Λ M) (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M) : M.F :=
  step_function_structure_entropy_decomposition_determinant.map_step_function (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c) (transfer_structure_embedding_tower_proportionality.val_of_eq_val j s c) (transfer_structure_embedding_tower_proportionality.val_preserving_map_top_eq_top j s c) ξ
variable (ξ η : martingale_type_via_monotone_linear_growth Λ M) (j : ℕ) (s : OnePoint K) (c : pair_with_step_bound M)
theorem proj_map_norm_preserved : (ξ.proj_map_x j s c).measure_m_equals_opaque_constant = ξ.measure_m_equals_opaque_constant := step_function_structure_entropy_decomposition_determinant.map_preserves_measure _ _ _ ξ
theorem proj_map_val_preserved : p_adic_norm_formula (ξ.proj_map_x j s c) = p_adic_norm_formula ξ := (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ ξ ξ).2
theorem monotone_under_transform : fin_sum_inclusion ξ η ≤ fin_sum_inclusion (ξ.proj_map_x j s c) (η.proj_map_x j s c) :=
  (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ ξ η).1
theorem dist_map_lipschitz : dist (ξ.proj_map_x j s c) (η.proj_map_x j s c) ≤ dist ξ η := by
  simpa [proj_map_x] using (step_function_structure_entropy_decomposition_determinant.map_lipschitz_one _ _ _).dist_le_mul ξ η
theorem proj_map_smul (a : ℝ≥0) : proj_map_x (a • ξ) j s c = a • ξ.proj_map_x j s c := step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ a ξ
theorem proj_map_of_embedded (y : M.F) : (ring_hom_agreement_on_vanishing_elements Λ y).proj_map_x j s c = c.map_gen_x.to_module_map y :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c).ring_hom_agreement_on_vanishing_elements _)
theorem proj_map_integrality : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate c.z c.z' (ξ.proj_map_x j s c) := fun _ => (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c).transitive_via _
theorem zero_chain_eq (hz : c.z = 0) : ξ.proj_map_x j s c = ξ.box_sum_over_finite_set s :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c).integrable_zero_2 hz _)
theorem proj_map_q_step_invariance : ξ.proj_map_x (j + 1) s (c.smul Λ.q) = ξ.proj_map_x j s c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank _ s _).lift_ae_eq_implies_eq (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c).bounded_succ_instance _)
theorem map_invariant_under_z_shift (c' : pair_with_step_bound M) (m : ℤ) (hz : c'.z = c.z.translate_step m)
    (hz' : c'.z' = c.z'.translate_step (-m)) :
    ξ.proj_map_x j s c' = ξ.proj_map_x j s c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c').lift_ae_eq_implies_eq ((transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c).congr m hz hz') _)
theorem _root_.entropy_decomposition_determinant.matrix_step_filtration_foundations.step_function_structure_matrix_step_filtration_foundations.map_commutes_with_group_action_martingale_evaluation_projection_properties (b : step_function_structure_matrix_step_filtration_foundations M) :
    (b.martingale_from_chain Λ j).proj_map_x j s c =
      b.proj_map_x (one_point_matrix_matrix_step_filtration_foundations (Λ.factorization_exponent_stability_result j s)) (by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero) c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c).retraction_gen_action _ (b.deg _))
theorem bilinear_gl_action_equiv [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.gamma_order_equiv γ).proj_map_x j s c = ξ.proj_map_x j (γ • s) c :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j (γ • s) c).gamma_order_equiv γ (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c) rfl _)
theorem compatible_with_hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (c' : pair_with_step_bound N)
    (hz : c'.z = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z) (hz' : c'.z' = finite_strict_complete_distance.lift_filter_from_submodule φ hφ c.z') :
    (ξ.hom φ hφ).proj_map_x j s c' = finite_strict_complete_distance.lift_filter_from_submodule φ hφ (ξ.proj_map_x j s c) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun _ => (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c).hom φ hφ (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c') hz hz' _)
theorem main_potential_bound (y : M.F) : derivation_image s y ξ - derivation_image s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    fin_sum_inclusion (c.map_gen_x.to_module_map y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.proj_map_x j s c) :=
  (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c).quotient_distance_bound y ξ
theorem step_distance_bound_by_compl (c' : pair_with_step_bound M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, displacement_bound_condition A B (c.z.step a) ∧ displacement_bound_condition A B (c.z'.step a) ∧
      displacement_bound_condition A B (c'.z.step a) ∧ displacement_bound_condition A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A)
    (a : ℝ) :
    valued_lattice.D1_lt_d ((ξ.proj_map_x j s c).step a) ((ξ.proj_map_x j s c').step a) ≤ 4 * finite_strict_complete_distance.theta_log_map B :=
  (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c).congruence_distance_bound (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c') hAB hs he _
theorem preserves_relation_under_construction {n n' : M.F} (hn : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (ξ.box_sum_over_finite_set t))
    (hz : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z) (hz' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' c.z') : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (ξ.proj_map_x j s c) :=
  fun a => (transfer_structure_embedding_tower_proportionality.satisfies_complete_lattice_valuation_rank j s c).relation_preservation_under_F hn hz hz' fun t => hξ t a
end martingale_type_via_monotone_linear_growth
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
