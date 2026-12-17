import Proofs.schmidt_frame_properties
import Proofs.frame_weight_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem ten_hypothesis_intermediate_implication_proof : inter_prop_j := by
  intro drop_prefix_x sp proj_omega_action en norm_ratio_bound_special eval_composed_with_w_nonzero I U' k₀ _ _ _ φ κ _ a hφ halg U F₀ K _ _ _ _ _ _ Φ X₀ X g n₀ n₁ N L z s b e hU hl hX hf
  subst hU
  obtain ⟨σ, hσ⟩ := sp.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ k₀ F₀ dual_algebraic_closure_Q _ _ _ hl
  obtain ⟨M, Q, hQ⟩ := en k₀ F₀ X₀ s b hf.branch L
  obtain ⟨C, hC⟩ := drop_prefix_x.clear I U k₀ φ κ a hφ halg ⊤ _ ((drop_prefix_x.mon k₀ ⊤).prod ℕ (weight_set n₀ n₁) _ fun w _ =>
    (drop_prefix_x.mat k₀ (Fin M) ⊤ _ (fun τ => (exponential_weight_set Q (e w)).map τ.φ) _ (fun i j => (drop_prefix_x.alg k₀ ⊤).atom _ trivial)
      ((norm_ratio_bound_special k₀ ⊤).1 s M w b (fun j => (Q j).val X₀.x) (fun _ => trivial) fun _ => trivial)).2.1)
  refine ⟨C, ?_⟩
  filter_upwards [hC, eval_composed_with_w_nonzero _ _ k₀ F₀ dual_algebraic_closure_Q _ _ _ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf, eventually_range_preserved sp hl hσ hX hQ,
    eventually_eval_commutes_with_sigma hσ hX Q, (eventually_all_finset (weight_set n₀ n₁)).mpr fun w _ => eventually_commutes_with_map hσ Q (e w)]
    with i h1 h2 h3 h4 h5 F _ _ _ hF
  obtain ⟨m, m1, double_poly_map, implication_chain_7⟩ := h1 F hF
  refine ⟨m, m1, double_poly_map, fun v frame_derivative_formula hu w hw => ⟨(h2.basis w hw).1.2, fun c => ?_⟩⟩
  have power_2 (w : ℕ) (hw : w ∈ weight_set n₀ n₁) := proj_omega_action dual_algebraic_closure_Q (K i) (X i) s _ h2.branch L w M _ _ _
    (by have := weight_in_range_bounds hf.low.2.1 hf.low.2.2 hw; omega)
    (h2.submodule_family_from_aux.1.mono (weight_in_range_bounds hf.low.2.1 hf.low.2.2 hw).2) h3 (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (h2.basis w hw).1)
  simp only [h4] at power_2
  have pos (w : ℕ) (hw : w ∈ weight_set n₀ n₁) (j) :
      0 < wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w j := by
    obtain ⟨c, h, h'⟩ := ((power_2 w hw).2.2 v).1 j
    exact h' ▸ v.pos h
  have hm : 0 < v m := v.pos (Nat.cast_ne_zero.mpr m1)
  have one (w : ℕ) (hw : w ∈ weight_set n₀ n₁) :=
    ((drop_prefix_x.row_at_label dual_algebraic_closure_Q (Fin M) _ ((exponential_weight_set Q (e w)).map (φ i))).2 v _ fun j => (pos w hw j).le).2.2
  have le : height_bound_valuation_norm_height_bounds v ((exponential_weight_set Q (e w)).map (φ i)) (wt v (fun j => φ i (b j)) (fun j => φ i ((Q j).val X₀.x)) w) ≤
      Real.exp (-Real.log (v m)) := by
    rw [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) (implication_chain_7 v frame_derivative_formula)
    rw [← Finset.mul_prod_erase _ _ hw]
    exact le_mul_of_one_le_right (zero_le_one.trans (one w hw).1)
      (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun w' hw' =>
        (one w' (Finset.mem_of_mem_erase hw')).1)
  obtain ⟨p1, -, p2⟩ := power_2 w hw
  rw [h5 w hw] at p1 p2
  obtain ⟨d1, d2⟩ := (drop_prefix_x.negative_inner_sum dual_algebraic_closure_Q (Fin M) _ v _ _ frame_derivative_formula fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    ((one w hw).2.2 (p1 (h2.basis w hw).1.1) (pos w hw)) c
  rw [(p2 v).2 frame_derivative_formula hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos w hw j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
