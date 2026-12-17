import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root
import Proofs.valuation_residue_approximation

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem valuation_sum_identity_conditional_valuation_residue_field_approximation_3 : prop_implication_f_extended_scheme_cofinal_bounds := by
  intro hC hK h_module_ext hF hS morphism_evaluation_at_points h_intro_133 L Ω F _ _ _ _ _ _ b S V hb hV f β hf hβ a ha h1
  have ch := h_module_ext L Ω F b S V hb hV f hf
  have := hb.valuation_field_infinite
  have poly_f := fun i => (hV.red_ne_zero_iff_val_eq_one (h1 i).le).1 (h1 i)
  have a0 : a ≠ 0 := fun h => by simpa [h] using h1 β.1
  have fin : {γ : S.dependent_pair_type | V.is_wth_power_form f γ ∧ V.ev γ a = 0}.Finite := by
    refine (Set.finite_iUnion fun i => (hC.valuation_finite_support_3 L (S.K i) _ (poly_f i)).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h2, h3⟩
    exact Set.mem_iUnion.2 ⟨i, P, fun h => (P.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC (poly_f i) (ch.reg a ha _ h2)).2 h h3, rfl⟩
  obtain ⟨g, hg, sep⟩ := hS L Ω F b S V hb hV f (insert β fin.toFinset) hf fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    exacts [hβ, (fin.mem_toFinset.1 hγ).1]
  obtain ⟨n, hn⟩ := h_intro_133 L Ω F b S V hb hV f hf g hg
  obtain ⟨ν, hν⟩ := Infinite.exists_notMem_finset
    (fin.toFinset.image fun γ => (V.ev γ (f ^ n) - V.ev β (f ^ n)) / (V.ev β g - V.ev γ g))
  obtain ⟨hf', p1, p2⟩ := hn ν
  obtain ⟨R, hR⟩ := ch.ring
  have cm := ch.const _ (hb.sum_log_terms_bounded ν)
  have m1 : f ^ n ∈ V.A Ω f := hR.le (R.pow_mem (hR.ge ch.self) n)
  have double_poly_map : card_le_pow_self Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge cm) (hR.ge hg))
  have product_gaussian_measure : ∀ γ, V.is_wth_power_form f γ → V.ev γ a = 0 → V.ev γ (f ^ n + card_le_pow_self Ω ν * g) = V.ev β (f ^ n + card_le_pow_self Ω ν * g) →
      V.affine_line_cover_data Ω f β γ := fun γ h2 h3 h4 => by
    have hγ := fin.mem_toFinset.2 ⟨h2, h3⟩
    refine sep β (Finset.mem_insert_self _ _) γ (Finset.mem_insert_of_mem hγ) (by_contra fun h5 => hν ?_)
    rw [ch.ev_add_tree_pullback_submodule _ h2 _ m1 _ double_poly_map, ch.ev_add_tree_pullback_submodule _ hβ _ m1 _ double_poly_map, ch.val_X_multiplicative _ h2 _ cm _ hg, ch.val_X_multiplicative _ hβ _ cm _ hg,
      ch.ev_algebraMap_eq_id γ _ ν (by simp), ch.ev_algebraMap_eq_id β _ ν (by simp)] at h4
    exact Finset.mem_image.2 ⟨γ, hγ, by rw [div_eq_iff (sub_ne_zero.2 h5)]; linear_combination h4⟩
  have implication_chain_7 : f ^ n + card_le_pow_self Ω ν * g ∈ V.A Ω f := hR.le (R.add_mem (hR.ge m1) (hR.ge double_poly_map))
  generalize f ^ n + card_le_pow_self Ω ν * g = f' at *
  have eA : V.A Ω f' = V.A Ω f := by simp only [valuation_reduction_data_reduced_basis_valuation.A, p1]
  refine (tsum_congr_conditions (fun x hx => ⟨fun h => ⟨(p1 x).2 h.2.1, h.2.2 f' implication_chain_7⟩, fun h => ?_⟩)
    fun _ _ _ => rfl).trans ((hF L Ω F b S V hb hV f' a (V.ev β f') hf' h1).trans (tsum_congr_conditions
      (fun γ hγ => ⟨fun h => ?_, fun h => ⟨(p2 γ).2 h.2.1, (h.2.2 f' implication_chain_7).symm⟩⟩) fun _ _ _ => rfl))
  · obtain ⟨γ, hγ⟩ := (morphism_evaluation_at_points L Ω F b S V hb hV f' hf').1 x h.1 (hb.le_of_tendsto_const h.2)
    have c1 : V.height_function_structure_valuation_module_main_theorems b f γ x := ⟨(p2 γ).1 hγ.1, (p1 x).1 h.1, eA ▸ hγ.2.2⟩
    have h2 : x.val a = 0 := by_contra fun h2 => (or_self_iff.1 hx) ((x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC a0 (ha.1 x c1.2.1)).1 h2)
    exact (ch.transition_invariant_iff γ β x c1).2 (germ_symmetric (product_gaussian_measure γ c1.1 (hb.ultrametric_separation (c1.2.2 a ha) (by simp [h2]))
      (hb.ultrametric_separation (c1.2.2 f' implication_chain_7) h.2)))
  · have h2 := (p2 γ).1 h.1
    exact product_gaussian_measure γ h2 (by_contra fun h3 => (or_self_iff.1 hγ) ((γ.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC (poly_f _) (ch.reg a ha _ h2)).1 h3)) h.2

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
