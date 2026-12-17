import Proofs.bounded_degree_implications
import Proofs.transcendence_degree_adjoin
import Proofs.height_valuation_bounds_3
import Proofs.alg_hom_to_base_field
import Proofs.interpolation_degree_bounds
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.trans_degree_adjoin.Y
open MvPolynomial IntermediateField Set
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem y_module_result (eval_witness_bounded_height : transcendence_main_conjectures.Y.prop_field_generation_by_ratios) (Y_from_hypotheses : transcendence_main_conjectures.Y.prop_intermediate_field_decomposition) (pow : derivation_approximation_framework.steinberg_definition) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (down : derivation_approximation_framework.height_property_simplified_transfer) (binomial_poly_def : effective_complexity_bounds.ranking_property) (arbitrary_element_extension : effective_complexity_bounds.effective_transfer_property)
    (h_effective_transcendence : effective_complexity_bounds.effective_transcendence_bounds) (ids : effective_complexity_bounds.effective_algebraic_independence) : transcendence_main_conjectures.Y.prop_optimal_tuple_existence := by
  intro monomial_weight wp
  obtain ⟨C₁, box_power, eval_witness_bounded_height⟩ := eval_witness_bounded_height monomial_weight
  obtain ⟨C₂, box_scalar_multiple, Y_from_hypotheses⟩ := Y_from_hypotheses
  refine ⟨_, fun _ => le_rfl, fun s => ?_⟩
  intro K ι _ _ _ _ _ N T η n hT joint_filter hd
  obtain ⟨_, L, _, _, ξ, a', b', W, hξ, -, -, hW, nb, gt⟩ := hd
  have le : W ≤ adjoin K (range ξ) := hW.trans_le (delta_quadratic_membership ξ a' b')
  clear hW
  obtain ⟨a, ha, a0, rfl⟩ := eval_witness_bounded_height s K ι N T η n hT L ξ hξ W le gt
  obtain ⟨B, g, G, hB, hg, hG, hC⟩ := word_map_in_power valuation_approximation_interpolation.W.U_bound_by (box_power s)
  obtain ⟨Ω, F, _, _, _, _, _, _, _, _, cl, al, _, e, cartan_element_bracket_action, rfl⟩ := pair_def η
  obtain ⟨R, M, _, _, _, _, _, _, _, _, _, _, ρ, j, q, d, t, y, z, θ, ω, w, e', rfl, top, hX, property_transfer_to_module, fr, tt, h_e_prime_2, c1, c2, tb, monotone_in_g_independence_valuation, h_remaining_7,
    ⟨P, P0, coefficientwise_derivation_on_polynomial, nonvanishing_product_lambda_action_and_filtration⟩, hw, eq, gt', alg_indep_tactic⟩ := pre binomial_poly_def arbitrary_element_extension h_effective_transcendence ids down F cartan_element_bracket_action joint_filter n hT hξ ha a0 gt nb hB hg hG
  obtain ⟨r, poly_f, h1, h2, -⟩ := height_valuation_bounds.V.lead tb.1 P0 coefficientwise_derivation_on_polynomial nonvanishing_product_lambda_action_and_filtration
  obtain ⟨D, d', u, θ', P', d0, diff_times_count, tower_bounded_by_base_polynomial_evaluation_and_height, hx, p0, poly_range_in_domain, l⟩ := Y_from_hypotheses (effective_complexity_bounds.U 3 G + 2) dual_algebraic_closure_Q Ω R F M (Fin d) (Fin (N + 1) ⊕ ι) j q t y ω w e' cl al property_transfer_to_module fr
    tt h_e_prime_2 ⟨c1, tb, monotone_in_g_independence_valuation, θ, h_remaining_7, r.1, fun z => poly_f (Subtype.ext z), height_valuation_bounds.V.height_valuation_characterization.2 ⟨h1, Fin.forall_fin_one.2 h2⟩⟩ c2 hw eq gt' alg_indep_tactic
  obtain ⟨ζ, h3, h4, h5⟩ := fin pow sub (fun E _ _ _ => delta_integrality_discriminant.Y.pair_shift Ω K E) cartan_element_bracket_action top property_transfer_to_module D d0 tower_bounded_by_base_polynomial_evaluation_and_height (ack_pos 8 _)
    fun L _ _ _ _ => transcendence_basis_algebraic_extension_existence wp property_transfer_to_module tt diff_times_count tower_bounded_by_base_polynomial_evaluation_and_height hx p0 poly_range_in_domain l L
  exact ⟨_, hC _ (box_scalar_multiple _), ζ, fun i => (hX _).1 (h3 i), fun x h => h4 x fun i => (hX _).2 (h i), h5⟩
end transcendence_main_conjectures.trans_degree_adjoin.Y
