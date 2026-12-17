import Proofs.graph_label_homomorphism
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace graph_labels_and_bundle_constructions
open MvPolynomial reduced_basis_valuation
open scoped Classical

section
variable (hD : forcing_relation_axioms) (hT : definable_complex_functions_axioms) (h_divides : height_axioms_hold_transcendence_main_implications) (hP : complex_encoding_properties) (hR : homogeneous_eval_membership_relation)
variable {Γ : reduction_problem_data} {C : ∀ π, Γ.X π → two_generator_field_structure}
include hD hT h_divides hP hR

theorem cocycle_add (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : bounded_and_interpolates Γ C φ) (hψ : bounded_and_interpolates Γ C ψ) :
    bounded_and_interpolates Γ C fun π x => φ π x + ψ π x := by
  obtain ⟨D, cubic_expansion_param, nat_degree_eq_d, h_g_d_bound⟩ := height_one_set hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, cartan_element_bracket_action, he⟩ := hφ.1
  obtain ⟨e', h_e_prime, coroot_commutes_with_other_e⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, cartan_element_bracket_action.add h_e_prime, fun π x =>
    ((h_divides ℂ _).add _ _).trans (Nat.add_le_add (he π x) (coroot_commutes_with_other_e π x))⟩, ?_⟩
  have valuation_bound_7 := hC.pull (graph_hom_to_bool_product_label_graph Γ)
  have chain_tails_property : admissible_growth fun p => D ((graph_hom_to_bool_product_label_graph Γ).par p) := cubic_expansion_param.comp (graph_hom_to_bool_product_label_graph Γ).chain_from_atTop_convergence
  have v1 : is_section_with_fiber (graph_with_bool_product_label Γ) (fun _ => B) fun _ x w => x.2 (true, w) := analytic_pullback_graph_labels_and_bundle_constructions (hD.var (Γ := graph_with_constant_label Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : is_section_with_fiber (graph_with_bool_product_label Γ) (fun _ => B) fun _ x w => x.2 (false, w) := analytic_pullback_graph_labels_and_bundle_constructions (hD.var (Γ := graph_with_constant_label Γ) fun _ => Bool × B) fun _ w => (false, w)
  have witt_vector_iterated_verschiebung : is_section_with_fiber (graph_with_bool_product_label Γ) (fun _ => B) fun _ x => x.1.2 := is_section_with_fiber.pull (hD.var _) (Hom.incl_extended (graph_with_constant_label Γ) _)
  have valuation_subring_matrix_transfer := nonvanishing_of_bool_component hD hP chain_tails_property v1 true
  have product_manifold_block_decomposition := nonvanishing_of_bool_component hD hP chain_tails_property v1 false
  have lie_adjoint_and_bilinear_forms := nonvanishing_of_bool_component hD hP chain_tails_property v2 true
  have matrix_auxiliary_linear_relation_existence := nonvanishing_of_bool_component hD hP chain_tails_property v2 false
  have Z := fun {r} (hr : nonvanishing_on_variety (graph_with_bool_product_label Γ) r) => aeval_vanishes_on hD hT hP valuation_bound_7 hr
  refine norm_decomposition.congr (generic_exists_lift hD (Γ := graph_with_constant_label Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).submodule_of_sub (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).submodule_of_sub (D p.1) (fun w => v (false, w)) ∧
      ¬aeval (C p.1 x.1).z (q_cross_term (D p.1) fun m => v (true, false, m)) = 0 ∧
      ¬aeval (C p.1 x.1).z (q_cross_term (D p.1) fun m => v (false, false, m)) = 0 ∧
      aeval (C p.1 x.1).z (q_cross_term (D p.1) (fun m => v (true, true, m)) * q_cross_term (D p.1) (fun m => v (false, false, m)) +
        q_cross_term (D p.1) (fun m => v (false, true, m)) * q_cross_term (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (q_cross_term (D p.1) (fun m => v (true, false, m)) * q_cross_term (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).submodule_of_sub p.2 x.2)
    (hD.and (phi_equals hD (hφ.pull (graph_hom_to_bool_product_label_graph Γ)) chain_tails_property v1) (hD.and (phi_equals hD (hψ.pull (graph_hom_to_bool_product_label_graph Γ)) chain_tails_property v2)
      (hD.and (hD.not (Z product_manifold_block_decomposition)) (hD.and (hD.not (Z matrix_auxiliary_linear_relation_existence))
        (aeval_ratio_well_defined hD hT hP valuation_bound_7 (add_closed_under hT (nonvanishing_mul_graph_labels_and_bundle_constructions hT valuation_subring_matrix_transfer matrix_auxiliary_linear_relation_existence) (nonvanishing_mul_graph_labels_and_bundle_constructions hT lie_adjoint_and_bilinear_forms product_manifold_block_decomposition)) (nonvanishing_mul_graph_labels_and_bundle_constructions hT product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence)
          (nonvanishing_of_bool_component hD hP (admissible_growth.snd admissible_growth.id') witt_vector_iterated_verschiebung true) (nonvanishing_of_bool_component hD hP (admissible_growth.snd admissible_growth.id') witt_vector_iterated_verschiebung false))))))) fun p x => ?_
  show φ p.1 x.1 + ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, derivation_pair_in_closure, total_scale⟩ := exists_nonvanishing_pair_extension hR hP (hn p.1 x.1) (nat_degree_eq_d p.1 x.1) (h_g_d_bound p.1 x.1)
    refine ⟨v, e1, e2, derivation_pair_in_closure, total_scale, ?_⟩
    rw [← h, e1, e2, two_generator_field_structure.submodule_of_sub, two_generator_field_structure.submodule_of_sub, eq_comm, fraction_addition_rule derivation_pair_in_closure total_scale]
    simp only [map_add, map_mul]
  · rintro ⟨v, e1, e2, derivation_pair_in_closure, total_scale, h⟩
    rw [e1, e2, two_generator_field_structure.submodule_of_sub, two_generator_field_structure.submodule_of_sub, fraction_addition_rule derivation_pair_in_closure total_scale, ← h]
    simp only [map_add, map_mul]

theorem cocycle_mul (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : bounded_and_interpolates Γ C φ) (hψ : bounded_and_interpolates Γ C ψ) :
    bounded_and_interpolates Γ C fun π x => φ π x * ψ π x := by
  obtain ⟨D, cubic_expansion_param, nat_degree_eq_d, h_g_d_bound⟩ := height_one_set hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, cartan_element_bracket_action, he⟩ := hφ.1
  obtain ⟨e', h_e_prime, coroot_commutes_with_other_e⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, cartan_element_bracket_action.add h_e_prime, fun π x =>
    ((h_divides ℂ _).mul _ _).trans (Nat.add_le_add (he π x) (coroot_commutes_with_other_e π x))⟩, ?_⟩
  have valuation_bound_7 := hC.pull (graph_hom_to_bool_product_label_graph Γ)
  have chain_tails_property : admissible_growth fun p => D ((graph_hom_to_bool_product_label_graph Γ).par p) := cubic_expansion_param.comp (graph_hom_to_bool_product_label_graph Γ).chain_from_atTop_convergence
  have v1 : is_section_with_fiber (graph_with_bool_product_label Γ) (fun _ => B) fun _ x w => x.2 (true, w) := analytic_pullback_graph_labels_and_bundle_constructions (hD.var (Γ := graph_with_constant_label Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : is_section_with_fiber (graph_with_bool_product_label Γ) (fun _ => B) fun _ x w => x.2 (false, w) := analytic_pullback_graph_labels_and_bundle_constructions (hD.var (Γ := graph_with_constant_label Γ) fun _ => Bool × B) fun _ w => (false, w)
  have witt_vector_iterated_verschiebung : is_section_with_fiber (graph_with_bool_product_label Γ) (fun _ => B) fun _ x => x.1.2 := is_section_with_fiber.pull (hD.var _) (Hom.incl_extended (graph_with_constant_label Γ) _)
  have valuation_subring_matrix_transfer := nonvanishing_of_bool_component hD hP chain_tails_property v1 true
  have product_manifold_block_decomposition := nonvanishing_of_bool_component hD hP chain_tails_property v1 false
  have lie_adjoint_and_bilinear_forms := nonvanishing_of_bool_component hD hP chain_tails_property v2 true
  have matrix_auxiliary_linear_relation_existence := nonvanishing_of_bool_component hD hP chain_tails_property v2 false
  refine norm_decomposition.congr (generic_exists_lift hD (Γ := graph_with_constant_label Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).submodule_of_sub (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).submodule_of_sub (D p.1) (fun w => v (false, w)) ∧
      aeval (C p.1 x.1).z (q_cross_term (D p.1) (fun m => v (true, true, m)) * q_cross_term (D p.1) (fun m => v (false, true, m))) /
      aeval (C p.1 x.1).z (q_cross_term (D p.1) (fun m => v (true, false, m)) * q_cross_term (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).submodule_of_sub p.2 x.2)
    (hD.and (phi_equals hD (hφ.pull (graph_hom_to_bool_product_label_graph Γ)) chain_tails_property v1) (hD.and (phi_equals hD (hψ.pull (graph_hom_to_bool_product_label_graph Γ)) chain_tails_property v2)
        (aeval_ratio_well_defined hD hT hP valuation_bound_7 (nonvanishing_mul_graph_labels_and_bundle_constructions hT valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms) (nonvanishing_mul_graph_labels_and_bundle_constructions hT product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence)
          (nonvanishing_of_bool_component hD hP (admissible_growth.snd admissible_growth.id') witt_vector_iterated_verschiebung true) (nonvanishing_of_bool_component hD hP (admissible_growth.snd admissible_growth.id') witt_vector_iterated_verschiebung false))))) fun p x => ?_
  show φ p.1 x.1 * ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, -, -⟩ := exists_nonvanishing_pair_extension hR hP (hn p.1 x.1) (nat_degree_eq_d p.1 x.1) (h_g_d_bound p.1 x.1)
    refine ⟨v, e1, e2, ?_⟩
    rw [← h, e1, e2, two_generator_field_structure.submodule_of_sub, two_generator_field_structure.submodule_of_sub, div_mul_div_comm]
    simp only [map_mul]
  · rintro ⟨v, e1, e2, h⟩
    rw [e1, e2, two_generator_field_structure.submodule_of_sub, two_generator_field_structure.submodule_of_sub, div_mul_div_comm, ← h]
    simp only [map_mul]

theorem cocycle_inv (hC : transcendental_extension_transcendental_valuation_approximation_2 Γ C) {φ : ∀ π x, (C π x).K} (hφ : bounded_and_interpolates Γ C φ) : bounded_and_interpolates Γ C fun π x => (φ π x)⁻¹ := by
  obtain ⟨D, cubic_expansion_param, nat_degree_eq_d, -⟩ := height_one_set hD hT hP hR hC hφ hφ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, cartan_element_bracket_action, he⟩ := hφ.1
  refine ⟨⟨e, cartan_element_bracket_action, fun π x => ((h_divides ℂ _).inv _).trans_le (he π x)⟩, ?_⟩
  have valuation_bound_7 := hC.pull (graph_hom_to_bool_product_label_graph Γ)
  have chain_tails_property : admissible_growth fun p => D ((graph_hom_to_bool_product_label_graph Γ).par p) := cubic_expansion_param.comp (graph_hom_to_bool_product_label_graph Γ).chain_from_atTop_convergence
  have v1 : is_section_with_fiber (graph_with_bool_product_label Γ) (fun _ => B) fun _ x w => x.2 (true, w) := analytic_pullback_graph_labels_and_bundle_constructions (hD.var (Γ := graph_with_constant_label Γ) fun _ => Bool × B) fun _ w => (true, w)
  have witt_vector_iterated_verschiebung : is_section_with_fiber (graph_with_bool_product_label Γ) (fun _ => B) fun _ x => x.1.2 := is_section_with_fiber.pull (hD.var _) (Hom.incl_extended (graph_with_constant_label Γ) _)
  refine norm_decomposition.congr (generic_exists_lift hD (Γ := graph_with_constant_label Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).submodule_of_sub (D p.1) (fun w => v (true, w)) ∧
      aeval (C p.1 x.1).z (q_cross_term (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (q_cross_term (D p.1) (fun m => v (true, true, m))) = (C p.1 x.1).submodule_of_sub p.2 x.2)
    (hD.and (phi_equals hD (hφ.pull (graph_hom_to_bool_product_label_graph Γ)) chain_tails_property v1)
        (aeval_ratio_well_defined hD hT hP valuation_bound_7 (nonvanishing_of_bool_component hD hP chain_tails_property v1 false) (nonvanishing_of_bool_component hD hP chain_tails_property v1 true)
          (nonvanishing_of_bool_component hD hP (admissible_growth.snd admissible_growth.id') witt_vector_iterated_verschiebung true) (nonvanishing_of_bool_component hD hP (admissible_growth.snd admissible_growth.id') witt_vector_iterated_verschiebung false)))) fun p x => ?_
  show (φ p.1 x.1)⁻¹ = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, -⟩ := exists_nonvanishing_pair_extension hR hP (hn p.1 x.1) (nat_degree_eq_d p.1 x.1) (nat_degree_eq_d p.1 x.1)
    refine ⟨v, e1, ?_⟩
    rw [← h, e1, two_generator_field_structure.submodule_of_sub, inv_div]
  · rintro ⟨v, e1, h⟩
    rw [e1, two_generator_field_structure.submodule_of_sub, inv_div, ← h]

end
end graph_labels_and_bundle_constructions
end bounded_height_framework.algebraic_independence_bounding

