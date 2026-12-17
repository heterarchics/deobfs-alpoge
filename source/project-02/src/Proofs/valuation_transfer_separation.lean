import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

private theorem frame_K_eq_valuation_minus_one (cl : conjecture_bundle_reduced_basis_valuation) (hD : derivation_valuation_shift_property) {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]
    (Y : Frame k F) (R : valuation_subring_data_reduced_basis_valuation k F) {t : F} (ht : Y.D t = 1) (h : R.to_fin_conversion t ≠ 0) : Y.K R = R.to_fin_conversion t - 1 := by
  have hz := R.valuation_uniformizer_val cl.h_val_surjective
  obtain ⟨h0, hK⟩ := Y.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula R hz
  have := (((hD k F Y R _ hz).1 0 _ (derivation_restrict_scalars_zero ((Y.D R.frame_K_of_other_place)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.height_one_valuation_one cl.valuation_log_index_multiplicative_height_valuation_decompositio]) t h).2
  rw [hK, ← R.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio h0, ← this]
  simp [ht]

private theorem restrict_embedding_to_smaller_subalgebra (cl : conjecture_bundle_reduced_basis_valuation) {k F E : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field E]
    [Algebra k E] [alg_closed_char_zero_with_transcendental_ext k E] {x : F} (hx : ∀ c, x ≠ algebraMap k F c) (i : F →ₐ[k] E) (w : valuation_subring_data_reduced_basis_valuation k E) :
    ∃ y : valuation_subring_data_reduced_basis_valuation k F, (∀ f, w.upper_tail_sup 0 (i f) ↔ y.upper_tail_sup 0 f) ∧ ∀ f, y.upper_tail_sup 1 f → w.upper_tail_sup 1 (i f) := by
  have kernel_nonzero : w.R.comap i.toRingHom ≠ ⊤ := fun h => by
    have all : ∀ f, w.upper_tail_sup 0 (i f) := fun f =>
      (cl.valuation_ring_char k E w _).1 (ValuationSubring.mem_comap.1 (h ▸ ValuationSubring.mem_top f))
    have h0 : i (x - algebraMap k F (w.val (i x))) ≠ 0 := (map_ne_zero i).2 (sub_ne_zero.2 (hx _))
    have h1 := w.val_reduction_step cl (all x)
    have h2 := all (x - algebraMap k F (w.val (i x)))⁻¹
    rw [← i.commutes, ← map_sub, w.iff_le_valuation h0] at h1
    rw [map_inv₀, w.iff_le_valuation (inv_ne_zero h0), w.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio h0] at h2
    omega
  let y : valuation_subring_data_reduced_basis_valuation k F := ⟨_, fun c => ValuationSubring.mem_comap.2 (by simpa using w.h_algebra_map_mem_3 c), kernel_nonzero⟩
  have up : ∀ f, w.upper_tail_sup 0 (i f) ↔ y.upper_tail_sup 0 f := fun f => by
    rw [← cl.valuation_ring_char, ← cl.valuation_ring_char]
    rfl
  refine ⟨y, up, fun f hf => ?_⟩
  by_cases h0 : f = 0
  · exact Or.inl (by simp [h0])
  have h1 : i f ≠ 0 := by simpa using h0
  have := (up f⁻¹).not
  rw [map_inv₀, w.iff_le_valuation (inv_ne_zero h1), y.iff_le_valuation (inv_ne_zero h0), w.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio h1,
    y.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio h0] at this
  rw [y.iff_le_valuation h0] at hf
  exact Or.inr (by omega)

theorem main_implication_7 : prop_implies_lattice_reduction_valuation_main_results_7 := by
  intro cl hD k F _ _ _ _ X E _ _ _ i θ kernel_nonzero
  have hx : ∀ c, X.x ≠ algebraMap k F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have hx' : ∀ c, θ X.x ≠ algebraMap k E c := fun c h => hx c (θ.injective (h.trans (θ.commutes c).symm))
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 kernel_nonzero
  have rational_in_zmultiples_implies_zero : i f ≠ 0 := by
    rw [map_ne_zero]
    rintro rfl
    simp at hf
  obtain ⟨D, hD1⟩ := cl.exists_derivation_unit k E _ hx'
  let Y : Frame k E := ⟨θ X.x, D, hD1⟩
  have := cl.infinitely_many_valuations_2 k E
  obtain ⟨w, hw⟩ := ((Y.K.support.finite_toSet.union (cl.valuation_finite_support_3 k E _ (by simpa using hx' 0 : θ X.x ≠ 0))).union
    ((cl.valuation_finite_support_3 k E _ rational_in_zmultiples_implies_zero).union (cl.valuation_finite_support_3 k E _ (sub_ne_zero.2 hf)))).exists_notMem
  simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_setOf_eq, not_or, not_not] at hw
  obtain ⟨⟨period_matrix_col0, between_points_inequality⟩, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero⟩ := hw
  obtain ⟨y, residual_vector, parameter_y_at_least_one⟩ := restrict_embedding_to_smaller_subalgebra cl hx i w
  obtain ⟨y', existence_of_dense_element, h_nonsingular⟩ := restrict_embedding_to_smaller_subalgebra cl hx θ w
  refine ⟨y, fun d a a' ⟨hl, hp, hreg⟩ hi hθ => ?_⟩
  have h_eval_pair : y' ≠ y := by
    rintro rfl
    have h := y'.val_reduction_step cl ((residual_vector f).1 (Or.inr weight_vector_root_height_bounds_3_3.ge))
    have := w.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation (parameter_y_at_least_one _ h) (h_nonsingular _ h)
    simp only [map_sub, AlgHom.commutes, sub_sub_sub_cancel_right, w.iff_le_valuation (sub_ne_zero.2 hf)] at this
    omega
  have hl' : good_element_condition_growth_sequence_moments d a' := fun c => by rw [← i.commutes, hi, hl c, i.commutes]
  have h1 := (w.iff_le_valuation (sub_ne_zero.2 (hx' _))).1 (w.val_reduction_step cl (Or.inr between_points_inequality.ge))
  have h2 := frame_K_eq_valuation_minus_one cl hD Y w (t := θ X.x - algebraMap k E (w.val (θ X.x))) (by simp [Y, hD1]) (by omega)
  have h3 : y'.upper_tail_sup 0 (a X.x) := ((hD k F X y' _ (y'.valuation_uniformizer_val cl.h_val_surjective)).1 d a hl).2.1 (hreg y' h_eval_pair) _
    ((existence_of_dense_element _).1 (Or.inr between_points_inequality.ge))
  have h4 := ((hD k E Y w (θ X.x - algebraMap k E (w.val (θ X.x))) (by omega)).1 d a' hl').2.1 (by
    rw [map_sub, hθ, hl']
    exact w.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation ((existence_of_dense_element _).2 h3) (w.zero_algebraMap cl.trivial_on_base _)) (i y.frame_K_of_other_place)
    ((residual_vector _).2 (Or.inr (by rw [y.valuation_uniformizer_val cl.h_val_surjective]; norm_num)))
  rw [hi, residual_vector] at h4
  rcases h4 with h | h
  · rw [h, y.valuation_alt_zero_maps_to_zero] at hp
    omega
  · omega

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
