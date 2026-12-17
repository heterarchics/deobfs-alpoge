module

public import Proofs.continuous_lub_selection
import Proofs.rank_lipschitz_modularity
import Proofs.submodule_pow_relations

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace entropy_decomposition_determinant.surjective_valuation_structure.step_value_bounds
open ring_like_structure_on_relation ring_like_structure_on_relation.pure_filter_structure
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : surjective_valuation_structure 𝔏) {z z' : step_function_structure_entropy_decomposition_determinant 𝔏}

theorem step_mem_chain (S : 𝔏) : v.d_minus S ∈ v.T.C Unit := (v.pure S).1

theorem indicator_le_top (S : 𝔏) : v.d_minus S ≤ v.T.o := sub_pow_unit_eq_id v.T.o ▸ (v.pure S).2.1

theorem point_first_coord_in_unit_ball (z : step_function_structure_entropy_decomposition_determinant 𝔏) : (v.step_function_map z).pt.1 ∈ v.T.C Unit := v.T.pointwise_bound _ (v.step_function_map z).pt.2

theorem step_value_bound_by_height (hz : (range z.step).Finite) (c : ℝ) : v.d_minus (z.step c) ≤ v.T.power_sum_product_bound c (v.step_function_map z).pt.1 := by
  have le := (shift_le_iff c (v.T.power_in_span _ _ (step_mem_chain v _)) (point_first_coord_in_unit_ball v z)).2 ((v.range_finite_x z hz).1 (mem_range_self c))
  rwa [← sum_le_exp_ge_two _ _ (step_mem_chain v _), add_neg_cancel, shift_zero_eq_id_shift_lift_convexity (step_mem_chain v _)] at le

theorem exists_large_M_bound (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.step_function_map z).pt.1 ≤ v.T.power_sum_product_bound (-M) (v.d_minus (z.step c)) ⊔ v.T.power_sum_product_bound (-c) v.T.o := by
  have hs := step_function_structure_entropy_decomposition_determinant.finite_range_implies_step_function hz
  obtain ⟨R, -, -, top⟩ := hs.exists_extend_R
  refine ⟨max M₀ R, le_max_left _ _, (v.range_finite_x z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((shift_le_iff _ (step_mem_chain v _) zero_in_cone).2 (indicator_le_top v _)).trans
      (shift_antitone_in_t (neg_le_neg h₁) zero_in_cone)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((shift_le_iff _ (step_mem_chain v _) (step_mem_chain v _)).2 (v.d_minus.monotone (hs.anti h₁))).trans
      (shift_antitone_in_t (neg_le_neg (h₂.trans (le_max_right _ _))) (step_mem_chain v _))).trans le_sup_left
  · rw [top β h₂, v.lattice_map_bot_is_bot, shift_bot_x]
    exact bot_le

theorem meet_step_value_lower_bound (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.power_sum_product_bound c (v.step_function_map z).pt.1 ≤ v.T.shift_join φ (v.d_minus (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := exists_large_M_bound v hz (c - φ) c
  set S := v.d_minus (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := step_mem_chain v _
  have ho : v.T.o ∈ v.T.C Unit := zero_in_cone
  have indicator_weighted_sum_circuit_complexity_encoding := (shift_le_iff c (point_first_coord_in_unit_ball v z) ((v.T.C Unit).sup_mem (v.T.power_in_span _ _ hS) (v.T.power_in_span _ _ ho))).2 le
  rw [shift_sup_x _ (v.T.power_in_span _ _ hS) (v.T.power_in_span _ _ ho), ← sum_le_exp_ge_two _ _ hS, ← sum_le_exp_ge_two _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at indicator_weighted_sum_circuit_complexity_encoding
  have pure := meet_negation_identity (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, shift_zero_eq_id_shift_lift_convexity ho, shift_zero_eq_id_shift_lift_convexity hS] at pure
  refine (inf_le_inf_left _ indicator_weighted_sum_circuit_complexity_encoding).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.pow_le_pow_of_le_exponent_algebraic_independence_heights_3 φ hφ _ ho), inf_comm, pure, shift_join, sub_pow_unit_eq_id]

theorem translation_rel_bound_by_distance (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.d_minus (z.step c)) (v.T.shift_join φ (v.d_minus (z'.step (c - φ))))).toReal ≤ dist (v.step_function_map z) (v.step_function_map z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.tonorm_structure_entropy_decomposition_determinant.rank_relation_finite (v.step_function_map z).pt (v.step_function_map z').pt) ?_) (rel_bounded_by_dist _ _)
  calc v.T.rel (v.d_minus (z.step c)) (v.T.shift_join φ (v.d_minus (z'.step (c - φ))))
      ≤ v.T.rel (v.d_minus (z.step c)) (v.d_minus (z.step c) ⊓ v.T.power_sum_product_bound c (v.step_function_map z').pt.1) :=
        v.T.rel_antimono_right _ ((inf_le_inf_right _ (indicator_le_top v _)).trans (meet_step_value_lower_bound v hz' c hφ))
    _ = v.T.rel (v.d_minus (z.step c)) (v.T.power_sum_product_bound c (v.step_function_map z').pt.1) := v.T.rel_inf_eq_rel _ _
    _ ≤ v.T.rel (v.T.power_sum_product_bound c (v.step_function_map z).pt.1) (v.T.power_sum_product_bound c (v.step_function_map z').pt.1) := v.T.rel_mono_left_modular_lattice_metric_2 (step_value_bound_by_height v hz c) _
    _ = v.T.rel (v.step_function_map z).pt.1 (v.step_function_map z').pt.1 := rel_scaled_by_t c (point_first_coord_in_unit_ball v z) (point_first_coord_in_unit_ball v z')

end entropy_decomposition_determinant.surjective_valuation_structure.step_value_bounds
