import Proofs.valuation_subalgebra_property
import Proofs.valuation_fraction_ring
set_option autoImplicit false

namespace ideal_saturation_main_theorems.G
open valuation_poly_divisibility
theorem six_hypotheses_imply_conclusion_valuation_subalgebra_implications : extended_hypothesis_structure → adapted_step_submodule_bounds → integral_closure_and_intersection_property → valuation_monotonicity_property → valuation_strict_inequality_two_elements → integral_element_membership_valuation_subalgebra_implications → valuation_ring_inclusion_dim2 := by
  intro o loc_additive mv_poly_add_coeff cr bound_card_product_function_space predicate_pullback_morphism N r K R _ _ _ _ x x' ψ v v' G O fiber_over_set
  obtain ⟨-, -, -, -, -, g⟩ := id v
  obtain ⟨-, -, -, -, -, g'⟩ := id v'
  obtain ⟨z, D, -, tb, du, -⟩ := id G
  have G_composition : derivation_approximation_framework.tangent_space_structure z D := ⟨FG_preserved_under_equiv g, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have x0 := map_ne_zero_2 g (tb.1.transcendental 0)
  have h_nonempty_witness := map_ne_zero_2 g' (tb.1.transcendental 0)
  obtain ⟨B, e, d, ⟨i, i0, sigma_fst_is_nat_fn⟩, h⟩ := loc_additive N K R x O x0 fiber_over_set
  obtain ⟨B', e', -, ⟨l, integral_operator_analytic, term_mul⟩, h'⟩ := loc_additive N K R x' O h_nonempty_witness fiber_over_set
  have f := adjugate_matrix_from_b g i0 ((h i i0).1 sigma_fst_is_nat_fn)
  have := lift_fraction_ring f
  have nm := (mv_poly_add_coeff N 2 K R x z D O v G_composition fiber_over_set).2
  rw [← e] at nm
  have key : ∀ j, x' j / x' l ∈ B := predicate_pullback_morphism N K R B O (fun j => x' j / x' l) d nm term_mul fun U entrywise_differentiability_quadratic_form_factorization m j => by_contra fun n => by
    have C_r2_times_combined_plus_T_pow (c : K) : algebraMap K R c ∈ U := (entrywise_differentiability_quadratic_form_factorization _ (B.algebraMap_mem c)).1
    obtain ⟨A, a, -, -, k⟩ := loc_additive N K R x U x0 C_r2_times_combined_plus_T_pow
    obtain ⟨A', a', dA, -, k'⟩ := loc_additive N K R x' U h_nonempty_witness C_r2_times_combined_plus_T_pow
    have my := (k' l integral_operator_analytic).1 m
    have nm' := (mv_poly_add_coeff N 2 K R x' z D U v' G_composition C_r2_times_combined_plus_T_pow).2
    rw [← a'] at nm'
    obtain ⟨⟨w, p, q, s⟩, t⟩ := index_type_constructor o.valuation_extension_property_instance G_composition.fg tb entrywise_differentiability_quadratic_form_factorization dA f (adjugate_matrix_from_b g' integral_operator_analytic my) nm' (my j) n
    obtain ⟨⟨u, c, -⟩, -⟩ := mv_poly_add_coeff N 2 K R x z D U v G_composition C_r2_times_combined_plus_T_pow
    have le : A ≤ B := (k i i0).2 B entrywise_differentiability_quadratic_form_factorization ((h i i0).1 sigma_fst_is_nat_fn)
    have mu (j) : u j ∈ A := by
      have := c.1 j
      rwa [← a] at this
    have complement_wrt_subalgebra_sup (j) : w j ∈ valuation_ring_ideal_equivalence.modular_action_structure K x' U := by
      rw [← a']
      exact s j
    exact (bound_card_product_function_space K R U z w u D G_composition p q fun j => t _ (le (mu j))).not_ge (cr N 2 K R x z D U v G_composition C_r2_times_combined_plus_T_pow N r x' ψ u w G c complement_wrt_subalgebra_sup)
  rw [← e, ← e']
  exact SetLike.coe_subset_coe.2 ((h' l integral_operator_analytic).2 B d key)
end ideal_saturation_main_theorems.G
