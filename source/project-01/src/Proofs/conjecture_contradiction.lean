import Proofs.homogeneous_dependence
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial IntermediateField E291425
open reduction_valuation_roth (ratio_in_field)
variable {κ : Type} [Field κ]

theorem no_counterexample_to_main_conjecture (no_such_function_on_set : ∀ {κ : Type} [Field κ] {f : homogeneous_injective_system κ 2} {Y : Set (zero_counting_open_domain → κ)}, valuation_span_bounds f → eval_separating_set Y → linear_dependence_dichotomy f Y → False) : implication_chain_to_final_approximation_germ_main_3 := fun trace_inequality_for_minimal_weight mem h_mem_15 h_main_implication_11 h_final_approx κ Ω _ _ _ _ _ _ f d2 P p φ e N Z₂ O kt Y nu sum_is_type_fn cl eval_composed_with_w_nonzero tt fx => by
  have alg_closed_val_extension_root := fun h => no_such_function_on_set h eval_composed_with_w_nonzero fx
  have extended_model := fun h => (h_final_approx κ f d2 kt Y cl h eval_composed_with_w_nonzero tt).resolve_right alg_closed_val_extension_root
  have fj := (complex_structure_matrix.is_nonzero_homogeneous_intro f.jacobian_is_homogeneous f.nonzero_charzero).1
  by_cases h : valuation_algebraic_dependence_2 f f.to_matrix
  · exact extended_model ((trace_inequality_for_minimal_weight κ f d2 h).resolve_right alg_closed_val_extension_root)
  obtain ⟨E, hE, vec_val_eq_is_prop, param_b_k⟩ : ∃ E, Prime E ∧ E ∣ f.to_matrix ∧ ¬ valuation_algebraic_dependence_2 f E := by
    by_contra! c
    exact h ⟨fj, fun E a b => (c E a b).2 E a dvd_rfl⟩
  by_cases v : ∀ j, N j {a | aeval (p j a) E = 0}
  swap
  · obtain ⟨j, v⟩ := not_forall.1 v
    obtain ⟨b, hb⟩ := h_main_implication_11 κ Ω f d2 P p φ e N Z₂ E j nu hE vec_val_eq_is_prop param_b_k v
    exact extended_model ((mem κ f d2 b E hb).resolve_left param_b_k)
  have k : ∀ i j, N j {a | aeval (p j a) ((f.pow i).pull E) = 0} := fun i => by
    induction i with
    | zero => rwa [homogeneous_injective_system.pow_zero_morphism_pullback_composition, homogeneous_injective_system.pull_identity_morphism_pullback_composition]
    | succ i ih =>
      refine fun j => nu.mono j _ _ (fun a ha => ?_) ((nu.pre j _).1 (ih (j + 1)))
      obtain ⟨c, hc⟩ := nu.app j a
      rw [add_comm i 1, pullback_composition_of_powers, f.pow_one_2] at ha
      exact (congrArg (aeval · _) hc).trans ((aeval_smul_homogeneous_valuation_ring_hom_properties_8 ((f.pow i).pull_preserves_homogeneity (fj.val_aeval_dvd vec_val_eq_is_prop).2) c _).trans
        (mul_eq_zero_of_right _ ((f.pull_aeval_commute _ _).symm.trans ha)))
  have k' : ∀ u j, N j {a | aeval (p j a) (∏ i ∈ Finset.range u, (f.pow i).pull E) = 0} := fun u j => by
    induction u with
    | zero => exact nu.mono j _ _ (fun a ha => absurd ((map_one _).symm.trans ha) one_ne_zero) (v j)
    | succ u ih =>
      rw [Finset.prod_range_succ]
      exact nu.mono j _ _ (fun a ha => mul_eq_zero.1 ((map_mul _ _ _).symm.trans ha)) (nu.union j _ _ ih (k u j))
  exact (alg_closed_val_extension_root (h_mem_15 κ f d2 _ O E sum_is_type_fn hE (fj.val_aeval_dvd vec_val_eq_is_prop) param_b_k fun A n u ⟨w, hw⟩ j => nu.mono j _ _ (fun a ha => eq_zero_of_pow_eq_zero
    (n := n) ((map_pow _ _ _).symm.trans ((congrArg _ hw).trans ((map_mul _ _ _).trans (mul_eq_zero_of_left ha _))))) (k' u j))).elim


end height_chain_conjectures.approximation_germ_main
