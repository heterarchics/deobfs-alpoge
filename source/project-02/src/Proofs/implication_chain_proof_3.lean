import Proofs.choice_function_pullback
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open MvPolynomial definable_forcing_extension

theorem prop_implication_chain_f_holds_transcendence_main_implications : implication_chain_f_transcendence_main_implications_2 := by
  rintro tower_monotone_upper SL ⟨G, hG, L⟩
  exact {
    pure := forcing_trivial_predicate L
    not := forcing_negation hG L
    and := forcing_conjunction hG L
    or := forcing_disjunction hG L
    imp := forcing_implication hG L
    iff := forcing_iff hG L
    h_defs_field := fun left_kernel_of_one_minus_eps h => forcing_universal_quantifier hG L left_kernel_of_one_minus_eps (h _ (Hom.proj_sigma _ _) fun p => p.2)
    h_def_8 := fun left_kernel_of_one_minus_eps h => exists_witness_from_sigma hG L left_kernel_of_one_minus_eps (h _ (Hom.proj_sigma _ _) fun p => p.2)
    chain_tails_transfer := fun hn h => forall_bounded_from_sigma hG L hn (h _ (Hom.proj_sigma _ fun π => Fin (_ + 1)) (fun p => p.2.val) (fin_val_is_bounded hn))
    bracket_action_comp := fun hn h => exists_bounded_from_sigma hG L hn (h _ (Hom.proj_sigma _ fun π => Fin (_ + 1)) (fun p => p.2.val) (fin_val_is_bounded hn))
    h_congr_step := compose_extension_properties hG L
    base_change_property := transfer_property_via_extension
    h_congr_2 := fun h => exists_witness_from_W_extension hG L (h _ (Hom.incl_extended _ _) (fun _ x => x.2) (W_extension_surjective L _))
    h_wide_submodule := fun h => forall_witness_from_W_extension hG L (h _ (Hom.incl_extended _ _) (fun _ x => x.2) (W_extension_surjective L _))
    h_zero_result := fun h => exists_complex_witness_unit_extension hG L (h _ (Hom.incl_extended _ fun _ => Unit) (fun _ x => x.2 ()) (unit_extension_surjective L))
    h_congr := fun h => forall_complex_witness_unit_extension hG L (h _ (Hom.incl_extended _ fun _ => Unit) (fun _ x => x.2 ()) (unit_extension_surjective L))
    given := choice_pullback_existential hG L
    h_greedy_fix := choice_pullback_conjunction hG L
    var := W_extension_surjective L
    zero := aeval_zero_on_nonvanishing_polys hG L
    subst := choice_function_extension hG L SL
    T_r_determine_point := relation_respects_equality_definable_forcing_extension tower_monotone_upper }

end bounded_height_framework.algebraic_independence_bounding
