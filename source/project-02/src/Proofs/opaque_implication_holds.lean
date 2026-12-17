import Proofs.schmidt_frame_properties
import Proofs.frame_weight_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem hypothesis_implies_opaque_result2_holds : hypothesis_to_opaque_result_2 := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf
  obtain ⟨j, l, l', h1, h2, h3⟩ := hf.x
  have hb (w : ℕ) (hw : w ∈ weight_set n₀ n₁) : ∀ᶠ i in U, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (X i) w (fun j => Φ i (e w j)) ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
        ∀ a j, weighted_step_sum (X i) (fun j => Φ i (z j)) (J j) (Φ i (e w a)) = if a = j then 1 else 0 := by
    obtain ⟨h4, J, h5, reduction_coordinate_height_dichotomy⟩ := hf.basis w hw
    filter_upwards [(sp.triple_from_pair I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w).2 (hf.genus_2 ▸ hf.low.1)
      (by have := weight_in_range_bounds hf.low.2.1 hf.low.2.2 hw; omega) _ _ h4,
      eventually_all.mpr fun j => eventually_nonmembership_preserved hl.const b (J j).1, eventually_preserves_if_one_zero hl.const, eventually_all.mpr fun a =>
      eventually_all.mpr fun j => (sp.fiber_cardinality_bound_weierstrass_curve_lattice_embedding I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z (J j) (e w a)] with i a1 a2 a3 a_le_t_minus_invR_times_J_with_Q
    exact ⟨a1, J, fun j => ⟨(h5 j).1, (a2 j).mpr (h5 j).2⟩, fun a j => by rw [a_le_t_minus_invR_times_J_with_Q, reduction_coordinate_height_dichotomy, a3]⟩
  filter_upwards [(eventually_all_finset _).mpr hb, (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2, hX,
    eventually_inverse_shift_identity hl (z j) l l', (sp.conn_near_roots I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1,
    eventually_all.mpr fun j => hl.const.map_ne_zero_2 (hf.ne j), eventually_constant_main_conjecture_and_valuation_frame sp hl hX] with i a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7
  refine ⟨hf.low, a2.trans hf.genus_2, ⟨j, l, l', h1, h2, by rw [a3, h3, a_le_t_minus_invR_times_J_with_Q]⟩, ackermann_bound_by_A.mpr hf.branch, iterate_ack_four_le_ack_six, ⟨?_, hf.submodule_family_from_aux.2⟩, a1⟩
  have := hf.submodule_family_from_aux.1
  rwa [approximation_conditions_one_point_action_gl_transform, ← a7] at this

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
