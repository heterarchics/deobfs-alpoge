module

public import Proofs.continuous_lub_selection
import Proofs.lattice_measure_bounds
import Proofs.pow_submodule_relation

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace entropy_decomposition_determinant.theory_with_continuous_lub.step_value_bounds
open ring_like_structure_on_relation ring_like_structure_on_relation.pure_filter_structure
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏) {z z' : step_function_structure_entropy_decomposition_determinant 𝔏}

theorem box_limit (S : 𝔏) : v.conjugate_tau S ∈ v.T.C Unit := (v.pure S).1

theorem b_image_le_T_o (S : 𝔏) : v.conjugate_tau S ≤ v.T.o := by simpa only [ring_like_structure_on_relation.sub_pow_unit_eq_id] using (v.pure S).2.1

theorem point_in_unit_set (z : step_function_structure_entropy_decomposition_determinant 𝔏) : (v.step_function_map z).pt.1 ∈ v.T.C Unit := v.T.pointwise_bound Unit (v.step_function_map z).pt.2

theorem step_valuation_bound_step_value_bounds (hz : (range z.step).Finite) (c : ℝ) :
    v.conjugate_tau (z.step c) ≤ v.T.nat_poly_bound_growth_bound_predicates c (v.step_function_map z).pt.1 := by
  have hB := step_value_bounds.box_limit v (z.step c)
  rw [← shift_zero_eq_id_shift_lift_convexity hB, ← add_neg_cancel c, add_apply_2 c (-c) hB]
  exact (strict_mono_iff c (v.T.power_in_span _ _ hB) (point_in_unit_set v z)).2 ((v.range_finite_2 z hz).1 ⟨c, rfl⟩)

theorem sup_step_le_n (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.step_function_map z).pt.1 ≤ v.T.nat_poly_bound_growth_bound_predicates (-M) (v.conjugate_tau (z.step c)) ⊔ v.T.nat_poly_bound_growth_bound_predicates (-c) v.T.o := by
  obtain ⟨R, -, -, hR⟩ := (step_function_structure_entropy_decomposition_determinant.finite_range_step_implies hz).extend_rank_function
  refine ⟨max M₀ R, le_max_left _ _, (v.range_finite_2 z hz).2 ?_⟩
  rintro _ ⟨β, rfl⟩
  have hB := step_value_bounds.box_limit v
  rcases le_or_gt c β with hc | hc
  · rcases le_or_gt R β with hβ | hβ
    · simp only [hR β hβ, theory_with_continuous_lub.lattice_map_bot_is_bot, shift_preserves_bot, bot_le]
    refine le_sup_of_le_left (((strict_mono_iff _ (hB _) (hB _)).2 (v.conjugate_tau.monotone (z.anti hc))).trans ?_)
    exact antitone_in_time (by linarith [le_max_right M₀ R]) (hB _)
  · exact le_sup_of_le_right (((strict_mono_iff _ (hB _) zero_in_cone).2 (b_image_le_T_o v _)).trans
      (antitone_in_time (by linarith) zero_in_cone))

theorem infimum_le_t_evaluation (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.nat_poly_bound_growth_bound_predicates c (v.step_function_map z).pt.1 ≤ v.T.holds_for_small_eta φ (v.conjugate_tau (z.step (c - φ))) := by
  obtain ⟨M, hM, hle⟩ := sup_step_le_n v hz (c - φ) c
  have hB := step_value_bounds.box_limit v (z.step (c - φ))
  have hs := (v.T.C Unit).sup_mem (v.T.power_in_span (-M) _ hB) (v.T.power_in_span (-(c - φ)) _ zero_in_cone)
  have h1 := (strict_mono_iff c (point_in_unit_set v z) hs).2 hle
  rw [sup_shift_lift_convexity c (v.T.power_in_span _ _ hB) (v.T.power_in_span _ _ zero_in_cone), ← add_apply_2 _ _ hB,
    ← add_apply_2 _ _ zero_in_cone, show c + -(c - φ) = φ by ring] at h1
  have h2 := inf_absorption (φ := 0) (M := M - c) (v.pure (z.step (c - φ))) (by linarith)
  rw [neg_zero, shift_zero_eq_id_shift_lift_convexity zero_in_cone, shift_zero_eq_id_shift_lift_convexity hB, neg_sub, ← neg_add_eq_sub, inf_comm] at h2
  rw [ring_like_structure_on_relation.holds_for_small_eta, ring_like_structure_on_relation.sub_pow_unit_eq_id, ← h2, inf_sup_assoc_of_le _ (v.T.infl_bound_via φ hφ _ zero_in_cone)]
  exact inf_le_inf_left _ (by rwa [add_comm])

theorem rel_bound_by_scaled_distance (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ)
    {φ : ℝ} (hφ : 0 ≤ φ) : (v.T.rel (v.conjugate_tau (z.step c)) (v.T.holds_for_small_eta φ (v.conjugate_tau (z'.step (c - φ))))).toReal
      ≤ dist (v.step_function_map z) (v.step_function_map z') := by
  have h1 := le_inf (step_valuation_bound_step_value_bounds v hz c) (b_image_le_T_o v (z.step c))
  have h2 := inf_comm (v.T.nat_poly_bound_growth_bound_predicates c (v.step_function_map z').pt.1) v.T.o ▸ infimum_le_t_evaluation v hz' c hφ
  refine (ENNReal.toReal_mono (admissible_lattice_structure_entropy_decomposition_determinant_3.rel_C_L_finite _ _) ?_).trans (ring_like_structure_on_relation.relation_bounded_by_distance _ _)
  exact ((distance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 _ h1 _).trans (distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ _ h2)).trans
    ((distance_structure_entropy_decomposition_determinant.rel_meet_contract _ _ _ _).trans (rel_scaled_by_t c (point_in_unit_set v z) (point_in_unit_set v z')).le)

end entropy_decomposition_determinant.theory_with_continuous_lub.step_value_bounds
