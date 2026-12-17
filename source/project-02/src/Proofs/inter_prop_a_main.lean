import Proofs.frame_weight_bounds
import Proofs.valuation_ring_hom_props_3

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem main_theorem_inter_prop_a : intermediate_prop_a := by
  intro ad h_proj_omega cartan_element_bracket_action proj_omega_action L Ω F _ _ _ _ _ _ t hB hg C s N w M r b Q f hb hw hf hQ scaled_transcendence_basis hA ψ hψ
  have convolution_shift_identity_witt_vector_measure := ad.mean L Ω t hB
  obtain ⟨d1, d2, -⟩ := (ad.degree L Ω t hB F F F).basis (C.ν w) r f (scaled_transcendence_basis.2 ▸ hA) scaled_transcendence_basis.1
  have key : ψ = (-1 : ℝ) • fun β : ring_hom_data L t => neg_log (atom_2 Ω (C.ν w β) f) := by
    funext β
    obtain ⟨r', e, he, hon⟩ := hA.1 β
    obtain rfl : r' = r := by
      rw [← has_orthogonal_basis.finrank_eq_span_dim hon he, ← scaled_transcendence_basis.2, finrank_span_eq_card scaled_transcendence_basis.1, Fintype.card_fin]
    have hmem (i) : e i ∈ C.X.R w 0 := he ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg' using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (he ▸ dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 scaled_transcendence_basis i)
    have := hB.char
    have hu : valuation_to_absolute_value_valuation_norm_height_bounds β.1 (N.factorial : Ω) = 1 := by
      have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
      rw [map_natCast] at this
      simp [valuation_to_absolute_value_coeq, this]
    obtain ⟨-, p2, two_pow_le_ack_three⟩ := proj_omega_action Ω F C.X s b hb N w M Q r' e hw hf hQ hmem
    obtain ⟨two_pow_le_ack_three, pow_four_le_two_pow⟩ := two_pow_le_ack_three (valuation_to_absolute_value_valuation_norm_height_bounds β.1)
    have h1 : top_determinant_sup (valuation_to_absolute_value_valuation_norm_height_bounds β.1) (exponential_weight_set Q e) (wt (valuation_to_absolute_value_valuation_norm_height_bounds β.1) b (fun j => (Q j).val C.X.x) w) = 1 := by
      refine ((cartan_element_bracket_action.negative_inner_sum Ω _ r' (valuation_to_absolute_value_valuation_norm_height_bounds β.1) _ _ (valuation_to_absolute_value_nonarchimedean _) fun j => (two_pow_le_ack_three j).imp fun _ h => h.2).2 fun a => ?_).1
      rw [← pow_four_le_two_pow (valuation_to_absolute_value_nonarchimedean _) hu a, valuation_to_absolute_value_coeq, h_proj_omega L Ω F t hB C.X β hg s b hb w hw _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem i))]
      have := hon a
      rw [derivation_interpolation_data.ν] at this
      rw [this, Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]
    have h2 : f = fun i => ∑ j, Matrix.of g i j • e j := funext fun i => (hg' i).symm
    have h3 := ((cartan_element_bracket_action.row_at_label Ω _ r' (exponential_weight_set Q e)).2 (valuation_to_absolute_value_valuation_norm_height_bounds β.1) (wt (valuation_to_absolute_value_valuation_norm_height_bounds β.1) b (fun j => (Q j).val C.X.x) w) fun j => by
      obtain ⟨c, -, hc⟩ := two_pow_le_ack_three j
      rw [hc]
      exact (valuation_to_absolute_value_valuation_norm_height_bounds β.1).nonneg c).1 (Matrix.of g)
    rw [hψ, Pi.smul_apply, h2, (p2 r' _).1, h3, h1, (ad.norm Ω F F β.1).det_divided_formula _ r' e _ hon]
    simp [neg_log, valuation_to_absolute_value_coeq]
  rw [key, convolution_shift_identity_witt_vector_measure.integral_axioms_2.smul _ _ d1, ← d2, scaled_transcendence_basis.2]
  exact ⟨convolution_shift_identity_witt_vector_measure.map₂ (fun a _ => -1 * a) _ _ (by simp) d1 d1, by ring⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
