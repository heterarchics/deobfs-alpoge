import Proofs.schmidt_frame_properties
import Proofs.frame_weight_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem main_result_83 : prop_a6_main_conjecture_and_valuation_frame := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ S D h_eventually_2 hD
  subst h_eventually_2
  have hg : 2 ≤ genus_2 k₀ F₀ := hD.genus_2 ▸ hD.low.1
  have instance_schmidt_bass_valuation_theory_3 := sp.triple_from_pair I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ
  have hc (ν : Fin S.g) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).stab_sup_pi ν = (D.stab_sup_pi ν).map (φ i) := by
    filter_upwards [eventually_commutes_with_map hσ D.Q (D.G ν 2), eventually_commutes_with_map hσ D.Q (D.G ν S.n₀), eventually_commutes_with_map hσ D.Q fun j => D.X.D (D.G ν S.n₀ j),
      eventually_commutes_with_map hσ D.Q (D.G ν S.n₁), eventually_commutes_with_map hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ - 1)),
      eventually_commutes_with_map hσ D.Q (D.G ν (2 * S.n₀ + S.n₁ + 1)), hX,
      eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.G ν S.n₀ j),
      eventually_all.mpr fun a => eventually_all.mpr fun j => sp.grid_pairs I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b
        (D.u a) hD.branch _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 ((hD.cell ν).2.2 2 (weight_ge_two _ _).1) j)] with i h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero
    simp only [← h7, (X i).hD, mul_one] at z_sub_x_ne_zero
    simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.stab_sup_pi, geometric_setup_linear_recurrence_and_polynomial_bounds.push, coefficient_bundle.map, h1, h2, h4, h5, reduction_coordinate_height_dichotomy, z_sub_x_ne_zero, h3, h_sub_ne_zero]
    rfl
  filter_upwards [eventually_all.mpr hc, eventually_commutes_with_map hσ D.Q' D.f, eventually_commutes_with_map hσ D.Q₁ D.f₁, eventually_eval_commutes_with_sigma hσ hX D.Q, eventually_eval_commutes_with_sigma hσ hX D.Q',
    eventually_eval_commutes_with_sigma hσ hX D.Q₁, (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2,
    (sp.conn_near_roots I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ S.s D.b).1, eventually_range_preserved sp hl hσ hX hD.clamped_quantized_step.1,
    eventually_range_preserved sp hl hσ hX hD.clamped_quantized_step.2.1, eventually_range_preserved sp hl hσ hX hD.clamped_quantized_step.2.2, eventually_constant_main_conjecture_and_valuation_frame sp hl hX,
    eventually_all.mpr fun ν => hl.const.map_ne_zero_2 (hD.cell ν).1,
    eventually_all.mpr fun ν => (hl.const.map_ne_zero_2 (hD.cell ν).2.1).and
      (hl.const.det ((D.stab_sup_pi ν).E.submatrix id S.σ)),
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w hw => (instance_schmidt_bass_valuation_theory_3 w).2 hg
      (by have := weight_in_range_bounds hD.low.2.1 hD.low.2.2.1 hw; omega) _ _ ((hD.cell ν).2.2 w hw),
    (instance_schmidt_bass_valuation_theory_3 S.m).2 hg (by have := hD.low; omega) _ _ hD.basis.1, (instance_schmidt_bass_valuation_theory_3 1).2 hg one_pos _ _ hD.basis.2, hl.const.one,
    hl.const.zero_2] with i h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result_2 hd_one_one h12 h13 one_minus_s_sq h_pow_le_3 pow_k_eq_16 apply_bound_lemma one_le_pow_eighteen u_pow_pos
  have hn : (D.push (X i) (φ i) (Φ i) (σ i)).color_count = D.color_count.map (φ i) := by
    simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.color_count, solution_data_main_conjecture_and_valuation_frame.map, funext h1]
    simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.push, h2, h3, h4, h5, reduction_coordinate_height_dichotomy]
  refine ⟨⟨hD.low, h7.trans hD.genus_2, z_sub_x_ne_zero.mpr hD.branch, ⟨h_sub_ne_zero, eval_sum_result_2, hd_one_one⟩, ?_, fun ν => ⟨h13 ν, ?_, h_pow_le_3 ν⟩, ⟨pow_k_eq_16, apply_bound_lemma⟩,
    ?_⟩, hn⟩
  · have := hD.submodule_family_from_aux
    simp only [approximation_conditions_one_point_action_gl_transform, ← h12] at this
    exact this
  · rw [h1 ν]
    exact fun h => (one_minus_s_sq ν).1 ((one_minus_s_sq ν).2.trans h)
  · rw [hn]
    exact ⟨(congrArg (·.map (φ i)) hD.unit.1).trans (Matrix.map_one _ u_pow_pos one_le_pow_eighteen),
      (congrArg (·.map (φ i)) hD.unit.2).trans (Matrix.map_one _ u_pow_pos one_le_pow_eighteen)⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
