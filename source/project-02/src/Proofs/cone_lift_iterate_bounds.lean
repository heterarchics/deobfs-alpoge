import Proofs.cone_system_height
import Proofs.growth_structure_lift

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 reduction_axioms

def cone_lift_property_1 : Prop := cone_generating_tuple_property → derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → distance_completeness.geometric_height_bound_statements.valuation_subring_existence_statement →
  ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → finite_solution_bound G → transcendence_height_bounds.derivation_extension_algebraic_approximation_derivation_extension G → derivation_valuation_main.transcendence_basis_existence_derivation_valuation_main G → cone_le_condition_lift G'
def cone_lift_property_2 : Prop := cone_generating_tuple_property → main_hypotheses_bundle_main_approximation_theorem → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → evaluation_at_maximal_ideal G →
  distance_completeness.geometric_height_bound_statements.pair_height_bound_statement_geometric_height_bound_statements G → height_bound_valuation_framework.local_log_inequality G → cone_global_height_bound_cone_fundamental_theory_2 G'
def cone_universal_property : Prop := ∀ G, distance_completeness.schmidt_subspace_theorem_instance_1 G → main_height_inequality_cone_fundamental_theory G

structure valuation_subring_axioms : Prop where
  present : cone_generating_tuple_property
  maps : cone_implication_chain_1
  divisors : cone_implication_chain_2
  power : cone_main_implication_cone_fundamental_theory_4
  height_one_set : cone_lift_transfer_1
  clear : cone_lift_transfer_2
  subfield : cone_lift_transfer_3
  space : cone_lift_transfer_4
  cone_lift_transfer_5_2 : cone_lift_transfer_5
  round : cone_lift_transfer_6
  cone_lift_transfer : cone_lift_transfer_7
  step : height_power_bounds
  steps : cone_lift_transfer_9
  small : cone_lift_transfer_10
  upper_set : implies_cone_nonempty
  val_ev_dominated_by_const : gauss_norm
  finite_place_uniformizer_existence : finite_place_uniformizer
  frames : implies_derivation_valuation
  triple_bound_transcendence_degree_height_bounds : implies_valuation_comparison
  integrality_cone : integrality_cone_fundamental_theory
  laurent : element_representation_property
  scale : coherent_pair_property
  cone : cone_implication_basic
  slice : cone_implication_extended
  restrict : iterative_approximation_estimates
  root_valuation_transfer_holds : nonarchimedean_place_implies_hensel_lift
  probabilistic_bound_universal_sigma : cone_main_implication_cone_fundamental_theory_3
  values : cone_lift_preserves_embedding
  norm_bound_term : cone_lift_preserves_weight_bound
  lift_preserves_val_reduction : cone_lift_preserves_val_reduction
  integral : cone_lift_preserves_over_triviality
  lift_preserves_height : cone_lift_preserves_local_height_cone_fundamental_theory_2
  cone_lift_preserves_bound : cone_lift_preserves_house_bound_cone_fundamental_theory_3
  score : cone_lift_preserves_another_property_cone_fundamental_theory_2
  dominance_via_pointwise_bounds : cone_lift_preserves_combined_property_cone_fundamental_theory_2
  cone_fundamental_theory : cone_property_1_cone_fundamental_theory_2
  cone_property : cone_property_2
  lift_height_one_above : prime_above_structure
  free : cone_property_3
  field : cone_galois_lift_property
  solutions : cone_property_5
  triple_from_pair : cone_property_6
  model : cone_property_7
  root : cone_property_8
  cone_property_nine : cone_property_9
  choice : cone_property_10
  cone_property_11_2 : cone_property_11
  height : cone_system_growth_property
  gaussian_space : cone_lift_property_1
  main_estimate_property_2 : cone_lift_property_2
  height_sum_diophantine_approximation_framework_2_2 : cone_universal_property

structure cone_iterated_property (G : ℕ → ℕ) : Prop where
  nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem
  tensor_add_subgroup_closure : adelic_structure.conductor_properties_conjecture
  derivative_of_minimal_polynomial : adelic_structure.discriminant_conductor_inequality
  sum_log_bound : composite_algebraic_properties_structure.sum_log_bound_dixon_abc_height_bounds
  pair : lift_chain_structure G^[99 ^ 0] distance_completeness.geometric_height_bound_statements.pair_height_bound_statement_geometric_height_bound_statements
  regular : lift_chain_structure G^[99 ^ 0] height_bound_valuation_framework.local_log_inequality
  height_sum_diophantine_approximation_framework_2_2 : lift_chain_structure G^[99 ^ 0] distance_completeness.schmidt_subspace_theorem_instance_1

variable {G : ℕ → ℕ}

theorem cone_iterate_bound (t : hypotheses G) (e : reduction_axioms.valuation_subring_axioms) (p : valuation_subring_axioms) :
    lift_chain_structure (iterated_99_composition (iterated_99_composition (iterated_99_composition (iterated_99_composition G))))^[99 ^ 1] cone_key_existence_property := by
  have h₀ := t.good
  have h₁ := h₀.iterated_99_composition
  have h₂ := h₁.iterated_99_composition
  have h₃ := h₂.iterated_99_composition
  have h₄ := h₃.iterated_99_composition
  have upper_half_digit := p.maps t.dual t.ext
  have inverse_determinant_scalar := p.divisors p.present (e.lift_preservation_theorems t.rational_scaling t.distinguished_elements_valuation_2 t.wronskian_indep)
    (e.triple_implication_lift t.distinguished_elements_valuation_2 t.dual t.ext)
  have ul := h₀.lift_induction_step 0 fun _ h => e.lift_invariance_2 t.conductor _ _ h (t.f_is_additive.at h₀ 0) (t.generator.at h₀ 0)
  have substitution_hom := h₀.lift_induction_step 0 fun _ h => e.integral_submodule_height_bound_conjectures_3 t.pole _ _ h (t.f_is_additive.at h₀ 0) (t.generator.at h₀ 0)
  have curry_pair := h₀.lift_induction_step 0 fun _ h => e.cut _ _ h (t.f_is_additive.at h₀ 0)
  have cl := h₀.lift_induction_step 0 fun _ h => p.clear _ _ h
  have full_witness_property := h₀.lift_induction_step 1 fun _ h => p.height_one_set p.present _ _ h (ul.at h₀ 1) (substitution_hom.at h₀ 1)
    (e.implies_property_c t.pole _ (t.iterate_map_j_property.at h₀ 1)) (curry_pair.at h₀ 1)
  have sp := h₀.lift_induction_step 2 fun _ h => p.space t.pole upper_half_digit inverse_determinant_scalar _ _ h (t.f_is_additive.at h₀ 2) (full_witness_property.at h₀ 2) (cl.at h₀ 2)
  have first_coord_increases := h₀.lift_induction_step 0 fun _ h => p.round t.wronskian_indep (e.val_factor_implies_der_subring t.mv_poly_coeff_bounds) _ _ h (t.f_is_additive.at h₀ 0)
    (t.shift_y.at h₀ 0) (t.upper_range_set_is_closed.at h₀ 0)
  have l₁ := t.f_is_additive.next h₀
  have fr := h₁.lift_induction_step 0 fun _ h => p.gaussian_space p.present t.dual t.ext t.valuation_subring_4 _ _ h (l₁.at h₁ 0)
    ((t.main_result_height_bound_roth_theorem_6.next h₀).at h₁ 0) (t.integral_over_F_implies_algebraic_over_O.at h₁ 0) (t.model.at h₁ 0)
  have val_le_sup := h₁.lift_induction_step 1 fun _ h => p.cone_lift_transfer_5_2 _ _ h (l₁.at h₁ 1) ((t.main_result_height_bound_roth_theorem_6.next h₀).at h₁ 1)
    ((full_witness_property.next h₀).at h₁ 1) (fr.at h₁ 1)
  have int_to_zmod_reduction := h₁.lift_base_case fun _ h => p.cone_lift_transfer _ _ h ((first_coord_increases.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.lift_induction_step 0 fun _ h => p.step upper_half_digit _ _ h (l₂.at h₂ 0) (((full_witness_property.next h₀).next h₁).at h₂ 0)
    ((val_le_sup.next h₁).at h₂ 0) (int_to_zmod_reduction.at h₂ 0)
  have al := h₃.lift_base_case fun _ h => p.steps _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.lift_induction_step 0 fun _ h => p.small upper_half_digit (p.power inverse_determinant_scalar) _ _ h (((l₂.next h₂).next h₃).at h₄ 0)
    (((((cl.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (((((sp.next h₀).next h₁).next h₂).next h₃).at h₄ 0)
    (al.at h₄ 0)

theorem cone_double_iterate_bound (t : hypotheses G) (p : valuation_subring_axioms) {H : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds H) (le : ∀ b, G b ≤ H b)
    (q : cone_iterated_property H) (small : lift_chain_structure H^[99 ^ 1] cone_key_existence_property) : lift_chain_structure (iterated_99_composition (iterated_99_composition H)) cone_system_growth_condition := by
  have up : ∀ {P}, lift_chain_structure G^[99 ^ 0] P → lift_chain_structure H^[99 ^ 0] P := fun f _ h => f _ fun b => (le b).trans (h b)
  have la := up t.f_is_additive
  have ce := up t.main_result_height_bound_roth_theorem_6
  have ge := up t.generator
  have upper_half_digit := p.maps t.dual t.ext
  have sr := p.root_valuation_transfer_holds p.restrict
  have sl := p.slice upper_half_digit (p.upper_set t.dual t.ext) p.val_ev_dominated_by_const (p.triple_bound_transcendence_degree_height_bounds upper_half_digit (p.frames t.distinguished_elements_valuation_2 t.dual p.finite_place_uniformizer_existence))
    p.integrality_cone p.laurent p.scale (p.cone t.dual t.ext p.scale)
  have va := h₀.lift_induction_step 0 fun _ h => p.values _ _ h (la.at h₀ 0)
  have cl := h₀.lift_induction_step 0 fun _ h => p.clear _ _ h
  have value_group_s := h₀.lift_induction_step 0 fun _ h => p.subfield upper_half_digit _ _ h (la.at h₀ 0) (ge.at h₀ 0)
  have group_span_via_action := h₀.lift_induction_step 0 fun _ h => p.solutions _ _ h (la.at h₀ 0)
  have first_coord_increases := h₀.lift_induction_step 0 fun _ h => p.root _ _ h (la.at h₀ 0)
  have proj_omega_action := h₀.lift_induction_step 1 fun _ h => p.norm_bound_term q.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (cl.at h₀ 1) (va.at h₀ 1)
  have im := h₀.lift_induction_step 1 fun _ h => p.lift_preserves_val_reduction t.wronskian_indep _ _ h (la.at h₀ 1) (va.at h₀ 1)
  have independent_2 := h₀.lift_induction_step 1 fun _ h => p.integral sr _ _ h (la.at h₀ 1) (ge.at h₀ 1) (va.at h₀ 1)
  have fa := h₀.lift_induction_step 1 fun _ h => p.main_estimate_property_2 p.present q.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (la.at h₀ 1) (va.at h₀ 1) (q.pair.at h₀ 1)
    (q.regular.at h₀ 1)
  have proper_subgroup_existence := h₀.lift_induction_step 1 fun _ h => p.field t.dual t.ext p.lift_height_one_above _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1)
  have instance_schmidt_bass_valuation_theory_3 := h₀.lift_induction_step 1 fun _ h => p.triple_from_pair _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1) (group_span_via_action.at h₀ 1)
  have pointwise_eq_of_set_family := h₀.lift_induction_step 1 fun _ h => p.cone_property_nine upper_half_digit p.scale sl _ _ h (la.at h₀ 1) (value_group_s.at h₀ 1) (first_coord_increases.at h₀ 1)
    (small.at h₀ 1)
  have ch := h₀.lift_induction_step 1 fun _ h => p.choice upper_half_digit _ _ h (la.at h₀ 1) (va.at h₀ 1) (first_coord_increases.at h₀ 1)
  have deg_lex_monomial_order := h₀.lift_induction_step 2 fun _ h => p.model p.scale _ _ h (la.at h₀ 2) (va.at h₀ 2) (proper_subgroup_existence.at h₀ 2) (instance_schmidt_bass_valuation_theory_3.at h₀ 2)
  have sf := h₀.lift_induction_step 2 fun _ h => p.lift_preserves_height upper_half_digit p.restrict _ _ h (la.at h₀ 2) (va.at h₀ 2) (fa.at h₀ 2)
  have sc := h₀.lift_induction_step 2 fun _ h => p.score q.nonempty_extension_existence_valuation_ideal_multiplicative_properties p.present _ _ h (va.at h₀ 2) (proj_omega_action.at h₀ 2)
    (p.height_sum_diophantine_approximation_framework_2_2 _ (q.height_sum_diophantine_approximation_framework_2_2.at h₀ 2))
  have gp := h₀.lift_induction_step 3 fun _ h => p.cone_lift_preserves_bound q.nonempty_extension_existence_valuation_ideal_multiplicative_properties _ _ h (la.at h₀ 3) (va.at h₀ 3) (im.at h₀ 3) (independent_2.at h₀ 3)
    (sf.at h₀ 3)
  have algebraic_dependence_scaling_algebraic_dependence_bounds := h₀.lift_induction_step 4 fun _ h => p.dominance_via_pointwise_bounds q.nonempty_extension_existence_valuation_ideal_multiplicative_properties upper_half_digit (p.probabilistic_bound_universal_sigma q.tensor_add_subgroup_closure q.derivative_of_minimal_polynomial q.sum_log_bound p.restrict) _ _ h
    (proj_omega_action.at h₀ 4) (fa.at h₀ 4) (gp.at h₀ 4) (sc.at h₀ 4)
  have mul_height_exp_bound_algebraic_dependence_transfer_3 := h₀.lift_induction_step 5 fun _ h => p.cone_property_11_2 q.nonempty_extension_existence_valuation_ideal_multiplicative_properties q.tensor_add_subgroup_closure _ _ h (la.at h₀ 5) (ce.at h₀ 5) (va.at h₀ 5)
    (pointwise_eq_of_set_family.at h₀ 5) (ch.at h₀ 5) (algebraic_dependence_scaling_algebraic_dependence_bounds.at h₀ 5)
  intro G' h
  refine p.height q.tensor_add_subgroup_closure (p.cone_fundamental_theory q.tensor_add_subgroup_closure p.scale p.restrict sr) (p.cone_property q.nonempty_extension_existence_valuation_ideal_multiplicative_properties q.tensor_add_subgroup_closure p.scale p.restrict)
    _ _ h₀.iterated_99_composition (fun g N F _ _ y hN => ?_) (deg_lex_monomial_order _ (h₀.pow_99_iterate_bounded_by_f_omega (by norm_num))) (mul_height_exp_bound_algebraic_dependence_transfer_3 _ (h₀.pow_99_iterate_bounded_by_f_omega (by norm_num)))
  obtain ⟨s, n, T, a, b, c, d⟩ := p.free _ h₀.iterated_99_composition g N F y hN
  exact ⟨s, n, T, a, b, c.trans (h g), d⟩

end bounded_height_framework.height_bound_conjectures_2.Cone
