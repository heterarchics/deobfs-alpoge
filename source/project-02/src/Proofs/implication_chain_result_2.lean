import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem main_implication_chain_result_2 : prop_imp_chain_h_lattice_reduction_valuation_main_results := by
  intro hC hD lt_max_right hK h_valuation_bound_4 k F _ _ _ _ X hg Q Δ hΔ
  have h_det_eq : ∀ P' : valuation_subring_data_reduced_basis_valuation Q.Φ Q.G, ∀ a a' A, Q.common_orthogonal a a' A →
      A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) =
        Q.j (a X.x) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j X.x))) := by
    intro P' a a' A hB
    rw [map_sub, hB.1, Q.frame.1, hB.2.2]
  have keep : ∀ P' : valuation_subring_data_reduced_basis_valuation Q.Φ Q.G, Q.list_not_in_image P' → ∀ a a' A, Q.common_orthogonal a a' A →
      P'.upper_tail_sup 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) → ∀ n g, P'.upper_tail_sup n g → P'.upper_tail_sup n (A g) := by
    intro P' hm a a' A hB h1 n g hg'
    have hz := ((hK k F X hg Q).2 P' hm).2.1
    have := ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).1 1 le_rfl h1 n g hg'
    simpa using this
  refine ⟨fun a a' A hB n f hf => keep Δ hΔ.1 a a' A hB ?_ n f hf, ?_⟩
  · rw [h_det_eq Δ a a' A hB, hΔ.2, hB.2.1, ← hΔ.2]
    exact Δ.val_residue_exists hC.val_residue_approx (hΔ.1 _)
  · intro P' hm kernel_nonzero
    obtain ⟨-, hz, -, θ, hθ⟩ := (hK k F X hg Q).2 P' hm
    have theta_is_integral_2 : Q.i ≠ θ := by
      intro h
      apply kernel_nonzero
      have hP : Q.equivariance_condition_scaled_gamma_and_measure_construction P' := ⟨hm, fun f => by rw [← hθ f, ← h]⟩
      exact (h_valuation_bound_4 k F X hg Q).unique hP hΔ
    obtain ⟨y, hy⟩ := lt_max_right k F X Q.Φ Q.i θ Q.integral_over_F_implies_algebraic_over_O theta_is_integral_2
    refine ⟨y, fun d a a' A hS hB f hf => ?_⟩
    have hn1 : ¬ P'.upper_tail_sup 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      intro h1
      apply hy d a a' hS hB.2.1
      intro f
      have hk := keep P' hm a a' A hB h1 1 _ (P'.val_residue_exists hC.val_residue_approx (hm f))
      rw [map_sub, hB.1, hB.2.2] at hk
      have h2 := P'.val_residue_exists hC.val_residue_approx (hm (a f))
      have h3 := P'.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation h2 hk
      have e : Q.j (a f) - algebraMap Q.Φ Q.G (P'.val (Q.j (a f))) -
          (Q.j (a f) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)))) =
          algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)) - P'.val (Q.j (a f))) := by
        rw [map_sub]; ring
      rw [e] at h3
      have := P'.valuation_algebra_map_one_iff_zero hC.trivial_on_base h3
      rw [hθ, hθ]
      exact sub_eq_zero.1 this
    have poly_split_bound : P'.upper_tail_sup 0 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      rw [h_det_eq P' a a' A hB]
      simpa using P'.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation (hm _) (P'.zero_algebraMap hC.trivial_on_base _)
    have h_measure_bound : A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) ≠ 0 := fun h => hn1 (Or.inl h)
    have add_order_eq_n : P'.to_fin_conversion (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) = 0 := by
      have h0 := (P'.iff_le_valuation h_measure_bound).1 poly_split_bound
      have h1 : ¬ 1 ≤ P'.to_fin_conversion (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := fun h => hn1 (Or.inr h)
      omega
    exact ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).2.2 h_measure_bound add_order_eq_n f hf

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
