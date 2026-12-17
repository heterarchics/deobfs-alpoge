import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem prop_imp_chain_o_lattice_reduction_valuation_main_results_2 : prop_imp_chain_o_lattice_reduction_valuation_main_results_3 := by
  intro cl hm hR L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd n μ hn hμ
  obtain ⟨hl, hch⟩ := hm.chains L Ω F t ht hg X b S M hM hB β hβ
  obtain ⟨complex_sign_to_zmod2, hcusp, hgen, -⟩ := hm.skel L S
  have extended_node_to_base : β ∈ S.count_in_N := (Finset.mem_filter.1 hβ).1
  have house_one_le_one_house_function_and_theta_polynomials : ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K β.1), ⟨β.1, P⟩ ∈ S.count_in_N → P = β.2 := by
    intro P hP
    have frame_derivative_formula : S.val β.1 = 1 := by
      have := complex_sign_to_zmod2 β.1
      rw [hd, h1] at this
      omega
    have := Finset.card_le_one.1 frame_derivative_formula.le ⟨β.1, P⟩ (Finset.mem_filter.2 ⟨hP, rfl⟩) β (Finset.mem_filter.2 ⟨extended_node_to_base, rfl⟩)
    exact eq_of_heq (Sigma.mk.inj (this.trans (Sigma.eta β).symm)).2
  refine ⟨n • (S.X β.1).K + Finsupp.single β.2 (n + ⌊neg_log μ / M.chain_property β⌋), ?_, fun q hq frame_derivative_formula hle => ?_⟩
  · rw [add_is_additive, degree_smul, witt_vector_single_valuation, cl.rank_formula_3, h1]
    push_cast
    have := (le_div_iff₀ hl).1 (Int.floor_le (neg_log μ / M.chain_property β))
    linarith
  · obtain ⟨hreg, -, hc⟩ := hch n hn q hq frame_derivative_formula
    have red := (hR L Ω F t ht hg X b S M hM).2 n β.1
    have kernel_nonzero : M.scaled_reduction X n q β.1 ≠ 0 := (red.2.2.1 q frame_derivative_formula.le).2 frame_derivative_formula
    have hpos : frame_sup_norm_reduced_basis_valuation X n b.1 q ≠ 0 := fun h0 => by
      have := (red.2.2.2.1 hn).2 q hq
      rw [frame_derivative_formula, h0] at this
      simp at this
    have h2 := log_nonneg_le_one hle
    rw [log_mul_nonneg hμ hpos] at h2
    rw [cl.valuation_ring_membership]
    intro P
    by_cases hP : P = β.2
    · subst hP
      right
      have h3 : -β.2.to_fin_conversion (M.scaled_reduction X n q β.1 * S.gen β ^ n) ≤ ⌊neg_log μ / M.chain_property β⌋ := by
        rw [Int.le_floor, le_div_iff₀ hl]
        push_cast
        linarith
      rw [cl.valuation_log_index_multiplicative_height_valuation_decompositio _ _ _ _ _ kernel_nonzero (zpow_ne_zero _ (hgen β).1), valuation_subring_data_reduced_basis_valuation.valuation_int_pow_scales _ cl.valuation_log_index_multiplicative_height_valuation_decompositio (hgen β).1, (hgen β).2,
        hcusp, if_pos extended_node_to_base] at h3
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same]
      linarith
    · have := hreg P fun h => hP (house_one_le_one_house_function_and_theta_polynomials P h)
      simpa [Finsupp.single_apply, Ne.symm hP] using this

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
