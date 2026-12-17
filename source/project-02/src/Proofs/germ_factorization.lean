import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root
import Proofs.valuation_residue_approximation

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem germ_factorization_implication_holds : base_implies_germ := by
  intro hC hK h_module_ext hS hO hB hL L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ
  have k := hK L Ω F b S V hb hV
  have ch := h_module_ext L Ω F b S V hb hV f hn.full
  have product_gaussian_measure := (hO L Ω F b S V hb hV f hn).2.2
  have go : V.affine_line_cover_data Ω f β (S.H_dominates_image β) := (product_gaussian_measure β _ hβ).2 (Or.inr rfl)
  have slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : V.height_function_structure_valuation_module_main_theorems b f β x), x.to_fin_conversion a =
      V.lift_to_pair_construction Ω β a + if β ∈ S.count_in_N then V.lift_to_pair_construction Ω (S.H_dominates_image β) a else 0 := fun a ha => by
    rw [hS L Ω F b S V hb hV f β a hn.full hβ ha, tsum_finite_support_eq_finset_sum _ _ {β, S.H_dominates_image β} fun γ h _ => by
      simpa using (product_gaussian_measure β γ hβ).1 h, Finset.filter_true_of_mem fun γ h => (product_gaussian_measure β γ hβ).2 (by simpa using h)]
    split_ifs with h
    · exact Finset.sum_pair (S.mem_onepoint_image_iff.1 h).symm
    · simp [S.not_mem_ramification_iff_fixed.1 h]
  have unit : ∀ s ∈ V.A Ω f, ∀ γ, V.is_wth_power_form f γ → V.ev γ s = 1 →
      s ≠ 0 ∧ V.v γ.1 s = 1 ∧ V.v γ.1 s⁻¹ ≤ 1 ∧ V.is_wth_power_form s⁻¹ γ := fun s hs γ hγ h =>
    size_bound_inv hC hV ⟨hs.2 _, ch.reg s hs γ hγ⟩ fun hh => one_ne_zero (h.symm.trans ((relation_iff_vanishing hC).1 hh).2.2)
  refine ⟨by_contra fun h => ?_, fun a ha => ?_, fun y hy => ?_, slope⟩
  · have pos : ∀ γ, V.is_wth_power_form f γ → 1 ≤ V.lift_to_pair_construction Ω γ (f - card_le_pow_self Ω (V.ev γ f)) := fun γ hγ => by
      have h1 : V.v γ.1 (f - card_le_pow_self Ω (V.ev γ f)) = 1 := (ch.val_ev_dominated_by_const _ _).2.trans (max_eq_left (hb.sum_log_terms_bounded _))
      rw [k.eq_adjoined_ideal_of_homogeneous_agreement γ _ 1 (by rwa [one_smul]), one_smul]
      exact (γ.2.iff_le_valuation ((hV.red_ne_zero_iff_val_eq_one h1.le).1 h1)).1 (approximation_by_eval hC hb hV ⟨ch.self.2 _, hγ⟩).2
    have h1 := slope _ (sub_ne_zero.2 (ch.frame_element_membership (algebraMap L Ω (V.ev β f))))
    rw [tsum_finite_support_eq_finset_sum _ _ ∅ fun x hx _ => absurd ⟨x, hx⟩ h, Finset.filter_empty, Finset.sum_empty] at h1
    have h2 := pos β hβ
    have h3 := pos _ go.2.1
    rw [← go.2.2 f ch.self] at h3
    simp only [card_le_pow_self] at h2 h3
    split_ifs at h1 <;> omega
  · obtain ⟨s, hs, s1, hsa⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
    have u := unit s hs β hβ s1
    have valuation_subalgebra_aeval : V.is_wth_power_form a β := by
      simpa [u.1] using (size_bound_mul hC hV ⟨u.2.2.1, u.2.2.2⟩ ⟨hsa.2 _, ch.reg _ hsa β hβ⟩).2
    refine ⟨valuation_subalgebra_aeval, fun x hx => ?_⟩
    have e1 : V.ev β (s * a) = V.ev β a := by
      unfold valuation_reduction_data_reduced_basis_valuation.ev at s1 ⊢
      rw [hV.cast_zmod_mul _ _ _ (hs.2 _) ha.2.1,
        β.2.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (ch.reg s hs β hβ) valuation_subalgebra_aeval, s1, one_mul]
    have h1 := hx.2.2 s hs
    have h2 := hx.2.2 _ hsa
    rw [e1, x.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (hs.1 x hx.2.1) (ha.1 x hx)] at h2
    have h3 := hb.le_of_tendsto_const h2
    rw [s1] at h1
    rw [map_mul, (hb.valuation_eq_one_iff_nonzero h1).2 one_ne_zero, one_mul] at h3
    have h4 : b ((x.val s - algebraMap L Ω 1) * x.val a) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h3
    convert b.map_sub_lt h2 h4 using 2
    rw [map_one]; ring
  · obtain ⟨s, hs, a, ha, s1, -, r1, r2⟩ := hB L Ω F b S V hb hV f β y hn hβ hy
    have u := unit s hs β hβ s1
    have u' := unit s hs _ go.2.1 (go.2.2 s hs ▸ s1)
    refine ⟨a / s, ⟨fun x hx => ?_, by simpa [u.2.1] using ha.2 _, by simpa [u'.2.1] using ha.2 _⟩, ?_, fun h => ?_⟩
    · have h1 := (x.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC u.1 (hs.1 x hx.2.1)).1 fun h => by simpa [h, s1] using hx.2.2 s hs
      simpa [div_eq_mul_inv] using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (ha.1 x hx.2.1) (x.integral_inv_of_unit_residue hC u.1 h1)
    · rw [hV.red_div (ha.2 _) u.2.1, r1, mul_div_cancel_right₀ _ ((hV.red_ne_zero_iff_val_eq_one (hs.2 _)).1 u.2.1)]
    · rw [hV.red_div (ha.2 _) u'.2.1, r2 h, Algebra.smul_def,
        mul_div_cancel_right₀ _ ((hV.red_ne_zero_iff_val_eq_one (hs.2 _)).1 u'.2.1)]

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
