module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main

public theorem valuation_chain_implication_valuation_extension_main_theorems : verification_structure_A → valuation_algebraic_independence_characterization → valuation_comap_generator_property → valuation_adjoin_integral_property → valuation_integer_subalgebra_existence := by
  intro k gauss_norm basis sep
  unfold valuation_integer_subalgebra_existence number_field_comap_valuation_scheme number_field_valuation_scheme
  intro _ K _ J _ s w T E M hT hE h_e_le_m hM F _ _ g x ζ hx hζ h_extra_hypothesis_9
  obtain ⟨w₀, hw₀⟩ := (k.dual_number_field_splitting_statement K (algebraMap K _)).2.1 s
  have hvc : ∀ c : K, w.comap ζ (algebraMap K F c) = s.v (algebraMap K _ c) := by
    intro c
    rw [Valuation.comap_apply, ← RingHom.comp_apply, hζ]
    exact ((gauss_norm s J).2 w T hT).2.1 _
  obtain ⟨T', h_sep_2, h_sep_condition, sep_result⟩ := sep K J s w T E M hT hE h_e_le_m hM F g x ζ hx hζ h_extra_hypothesis_9
  obtain ⟨complex_sign_to_zmod2, -⟩ := basis K J s w T E M hT hE h_e_le_m hM F g x ζ hx hζ h_extra_hypothesis_9
  have heq := (w.comap ζ).isEquiv_valuation_valuationSubring
  have height_one_integral_cond : height_one_spectrum_integral_condition w₀ T' (w.comap ζ).valuationSubring := by
    intro P
    rw [Valuation.mem_valuationSubring_iff, h_sep_condition P, Finset.sup_le_iff]
    constructor
    · intro h d
      by_cases hd : d ∈ P.support
      · have hd' := h d hd
        rw [Valuation.comap_apply, hvc] at hd'
        exact (hw₀ _).1 hd'
      · rw [MvPolynomial.notMem_support_iff.1 hd]
        simp
    · intro h d _
      rw [Valuation.comap_apply, hvc]
      exact (hw₀ _).2 (h d)
  obtain ⟨O', h_comap_bound, eventually_near_zero⟩ := k.valuation_ring_smooth_frame_criterion_smooth_frame_approximation_height_bounds_3 K F g w₀ (w.comap ζ).valuationSubring T' h_sep_2.1
    h_sep_2.2 height_one_integral_cond (fun y => (complex_sign_to_zmod2 y).imp fun _ hc => heq.eq_iff.1 hc) fun y hy => by
      obtain ⟨q, hq, hlt, house_one_le_one_house_function_and_theta_polynomials⟩ := (sep_result y).2 hy
      exact ⟨q, fun i => ⟨(hq i).2, (hq i).1⟩, heq.lt_one_iff_lt_one.1 hlt, heq.eq_one_iff_eq_one.1 house_one_le_one_house_function_and_theta_polynomials⟩
  refine ⟨O', eventually_near_zero.smooth, fun y hy => ?_⟩
  have hy' : y ∈ ((w.comap ζ).valuationSubring : Set F) := h_comap_bound ▸ hy
  exact hy'

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
