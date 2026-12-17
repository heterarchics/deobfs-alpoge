import Proofs.cone_generator_growth
import Proofs.iterate_approximation_transfer
import Proofs.dixon_abc_instance
import Proofs.different_discriminant_height
import Proofs.algebraic_independence_lift_bounds
import Proofs.degree_valuation_monotonicity
import Proofs.field_extension_coeff_bounds
import Proofs.lift_height_bound_2
import Proofs.valuation_ring_homomorphism_4
import Proofs.product_formula_instance
import Proofs.abs_val_rat_coe
import Proofs.lift_preserves_properties
import Proofs.field_power_lift_property
import Proofs.approximation_valuation_monotone
import Proofs.resultant_integrality_valuation
import Proofs.valuation_subring_lift
import Proofs.valuation_monomial_integrality
import Proofs.degree_monotonicity_conditions
import Proofs.valuation_norm_height_bound

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.distance_completeness bounded_height_framework.height_bound_valuation_framework reduction_axioms

theorem cone_iterate_four_frames {G₀ G : ℕ → ℕ} (t : good_growth_structure_lift_preservation_main_theorems G) (le : ∀ b, G₀ b ≤ G b) (frames : height_bound_multivariable G₀ G₀) :
    cone_iterated_property (iterated_99_composition (iterated_99_composition (iterated_99_composition (iterated_99_composition G)))) := by
  have h₀ := t.good
  have h₁ := h₀.iterated_99_composition
  have h₂ := h₁.iterated_99_composition
  have h₃ := h₂.iterated_99_composition
  have pl := product_formula_axioms_instance_valuation_wronskian_derivation_main
  have fr : lift_chain_structure G^[99 ^ 0] fun H => height_bound_multivariable H H := fun H h g σ ν _ _ _ _ ρ hc hρ F _ _ hF x v hx =>
    (frames g σ ν ρ hc hρ F hF x v hx).imp (height_bound_counting_lift.height_bound_growth_estimates.eval_vanishes_monotone ((le g).trans (h g)))
      fun b a a' ha ha' => (b a a' ha ha').trans (add_le_add le_rfl (Nat.cast_le.2 ((le g).trans (h g))))
  have to_rat_alg_hom := h₀.lift_induction_step 0 fun _ h => lift_preserves_height_bound_algebraic_independence_bounding_3 _ _ h
  have bool_flag_fin4 := h₀.lift_induction_step 0 fun _ h => Field.field_prop_lift_preserves_integral_bound _ _ h (t.f_is_additive.at h₀ 0)
  have unit_valuation_one_implies_isometry := h₀.lift_induction_step 0 fun _ h =>
    main_resultant_integrality t.wronskian_indep _ _ h (t.f_is_additive.at h₀ 0) (t.shift_y.at h₀ 0) (t.E_element_sum_zero.at h₀ 0)
  have residue_ring_hom_residue_ring_homomorphism := h₀.lift_induction_step 1 fun _ h => Field.field_prop_lift_preserves_height_bound _ _ h (t.f_is_additive.at h₀ 1) (to_rat_alg_hom.at h₀ 1)
  have witt_vector_iterated_verschiebung := h₀.lift_induction_step 1 fun _ h => transcendence_height_bounds.lift_preservation_main_result_approximation_derivation_extension _ _ h (t.f_is_additive.at h₀ 1) (bool_flag_fin4.at h₀ 1)
  have d_dx2 := h₀.lift_induction_step 2 fun _ h => weighted_family.lift_implies_height_bound_conclusion _ _ h (t.f_is_additive.at h₀ 2) (residue_ring_hom_residue_ring_homomorphism.at h₀ 2) (fr.at h₀ 2)
  have pt := h₀.lift_induction_step 2 fun _ h => implication_chain_one_instance_valuation_wronskian_derivation_main pl _ _ h (t.f_is_additive.at h₀ 2) (witt_vector_iterated_verschiebung.at h₀ 2)
  have fs := h₀.lift_induction_step 3 fun _ h => (lift_preserves_pair_properties_valuation_wronskian_derivation_main_3 pl _ _ h (t.f_is_additive.at h₀ 3) (t.main_result_height_bound_roth_theorem_6.at h₀ 3)).1 (d_dx2.at h₀ 3)
  have sh := h₀.lift_induction_step 3 fun _ h => lift_preserves_valuation_subring_existence _ _ h (t.f_is_additive.at h₀ 3) (t.main_result_height_bound_roth_theorem_6.at h₀ 3) (pt.at h₀ 3)
  have first_coord_increases := h₀.lift_induction_step (P := fun H => inductive_step_finite_place H (· = 1)) 4 fun _ h =>
    lift_preserves_property_c_height_bound_valuation_framework_2 _ _ h (t.f_is_additive.at h₀ 4) (sh.at h₀ 4) (unit_valuation_one_implies_isometry.at h₀ 4)
  have l₁ := t.f_is_additive.next h₀
  have c₁ := t.main_result_height_bound_roth_theorem_6.next h₀
  have ideal_subset_vanishing_set := h₁.lift_induction_step 0 fun _ h => geometric_height_bound_statements.main_theorem_lift_preserves_property t.dual t.ext t.valuation_subring_3 _ _ h (l₁.at h₁ 0)
    (c₁.at h₁ 0) (t.instance_construction_discriminant_height_main.at h₁ 0) (t.model.at h₁ 0)
  have pa := h₁.lift_induction_step 1 fun _ h => geometric_height_bound_statements.main_approximation_theorem_geometric_height_bound_statements pl _ _ h (l₁.at h₁ 1) (c₁.at h₁ 1)
    ((pt.next h₀).at h₁ 1) (ideal_subset_vanishing_set.at h₁ 1)
  have reduction_mod_W := h₁.lift_base_case (P := fun H => inductive_step_finite_place H fun _ => True) fun _ h => trivial_unit_group_transfer_instance pl _ _ h ((first_coord_increases.next h₀).at h₁ 0)
  have valuation_subalgebra_aeval := h₂.lift_induction_step 0 fun _ h => lift_preserves_trivial_unit_group_height_bound_valuation_framework_2 pl _ _ h ((l₁.next h₁).at h₂ 0) ((pa.next h₁).at h₂ 0)
    (reduction_mod_W.at h₂ 0)
  exact ⟨cone_map_preserves_property pl, adelic_structure.main_result_53,
    adelic_structure.different_ideal_norm_divisibility adelic_structure.different_not_divisible_by_prime_power_discriminant_height_main adelic_structure.main_result_53, heights_valuations_kahler.seq_elem.sum_log_bound,
    ((pa.next h₁).next h₂).next h₃, (valuation_subalgebra_aeval.next h₂).next h₃, (((fs.next h₀).next h₁).next h₂).next h₃⟩

theorem cone_ten_iterate_bound (e : reduction_axioms.conjunction_bundle_main_implication_framework) (p : Cone.conjunction_bundle_main_implication_framework) {G₀ G : ℕ → ℕ} (h₀ : good_function_structure_probabilistic_independence_bounds G) (h_subfield_le : ∀ b, G₀ b ≤ G b)
    (frames : height_bound_multivariable G₀ G₀) : lift_chain_structure (iterated_99_composition^[10] G) cone_system_growth_condition := by
  have t := hypotheses_imply_conclusion (h₀.iterate_f_omega_is_fast_growing 3) fun _ h => triple_lift_preserves_property_holds _ _ ⟨h₀, h⟩
  have le := fun b => ((h_subfield_le b).trans (h₀.iterate_f_omega_monotone 0 3 b)).trans ((h₀.iterate_f_omega_is_fast_growing 3).G_le_f_omega b)
  have to_function : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[10] G = f (f (f (f (f (f (f (f^[3] G))))))) := fun _ => rfl
  rw [to_function]
  generalize iterated_99_composition (iterated_99_composition^[3] G) = H at t le
  have h₄ := t.good
  exact cone_double_iterate_bound t p h₄.iterated_99_composition.iterated_99_composition.iterated_99_composition.iterated_99_composition (fun b => (((h₄.G_le_f_omega b).trans (h₄.iterated_99_composition.G_le_f_omega b)).trans
    (h₄.iterated_99_composition.iterated_99_composition.G_le_f_omega b)).trans (h₄.iterated_99_composition.iterated_99_composition.iterated_99_composition.G_le_f_omega b)) (cone_iterate_four_frames t le frames) (cone_iterate_bound t e p)

end bounded_height_framework.height_bound_conjectures_2.Cone
