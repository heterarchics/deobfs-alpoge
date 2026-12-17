module
public import Proofs.valuation_height_framework
public import Proofs.degree_bound_growth_iterate
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.height_bound_counting_lift.height_bound_growth_estimates

theorem opaque_lift_preserves_field_property : lift_preserves_field_property_height_bound_valuation_framework_3 := by
  classical
  intro G G' h_one_le_pow_5 intro_hypothesis_2 hC h_bound_42 g P T theta_in_nonunits F _ y hy
  have hG := h_one_le_pow_5.1
  let E : alg_indep_data_algebraic_independence_bounding := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := theta_in_nonunits.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (theta_in_nonunits.2.1.injective.of_comp)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) theta_in_nonunits.1
  have hcard : Fintype.card E.τ ≤ g + 1 := by
    show Fintype.card (Fin P.n) ≤ g + 1
    rw [Fintype.card_fin]; omega
  obtain ⟨hfin, h_forall_q_2⟩ := hC E (g + 1) hcard
  have h1 : g + 1 ≤ G^[1] g := hG.lower_tail_sup g
  have h2 : G (g + 1) ≤ G^[2] g := hG.iterate_bound_apply_g h1
  have h3 : G (G (g + 1)) ≤ G^[3] g := hG.iterate_bound_apply_g h2
  have h4 : G (G (G (g + 1))) ≤ G^[4] g := hG.iterate_bound_apply_g h3
  have hg1 : g + 1 ≤ G (g + 1) := (Nat.le_add_right _ 2).trans (hG.grows_at_least_b_plus_two _)
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation (G (g + 1)) P.x := by
    refine ⟨hcard.trans hg1, ?_, fun l => evaluation_divisibility_monotone (by omega) (theta_in_nonunits.2.2.1 l)⟩
    rw [Fintype.card_fin]; omega
  have h_extra_38 : bounded_family_operations (G (g + 1)) E.y hfin.toFinset := by
    refine ⟨?_, fun x hx => evaluation_divisibility_monotone hg1 ((Set.Finite.mem_toFinset hfin).mp hx)⟩
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h_forall_q_2
  obtain ⟨h, card_bound_10, height_bound_with_discriminant_height_and_lattice_definitions, existence_special_eigenvector⟩ := h_bound_42 E _ (Fin (P.M + 1)) P.x hfin.toFinset bounded_submodule_family P.adjoin_eq_top_3 h_extra_38
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, h_alg_indep_apply, sum_nonneg_3, h_coeff_degree_2⟩ := intro_hypothesis_2.2.2.2.2.2.2.2.2.1 E (G (G (g + 1))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => evaluation_divisibility_monotone ((by omega : g ≤ g + 1).trans (hg1.trans ((Nat.le_add_right _ 2).trans
        (hG.grows_at_least_b_plus_two _)))) (theta_in_nonunits.2.2.1 l)) card_bound_10 height_bound_with_discriminant_height_and_lattice_definitions
    exact Or.inl ⟨H, h_alg_indep_apply, poly_degree_monotone_algebraic_independence_bounding (h_one_le_pow_5.le h4 (by norm_num)) sum_nonneg_3, h_coeff_degree_2 F y hy hyh⟩
  · obtain ⟨z, h_z_mem, hzx⟩ := existence_special_eigenvector F y hy hyh
    refine Or.inr ⟨z, fun f hf => h_z_mem f ((Set.Finite.mem_toFinset hfin).mpr ?_), funext fun b => (hzx b).2⟩
    exact evaluation_divisibility_monotone (Nat.le_succ g) hf

end bounded_height_framework.height_bound_valuation_framework
