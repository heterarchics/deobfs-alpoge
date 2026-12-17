module
public import Proofs.interpolation_swap_structure
public import Proofs.uniform_random_variable_map
public import Proofs.basis_repr_measure_bound
public import Proofs.weight_consistency_reindex
public import Proofs.injective_swap_compose
public import Proofs.rat_integral_functional

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace swap_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
  {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (tangent_cone_condition : swap_structure I sigma_or_identity)

theorem D_ul_v (v : tangent_cone_condition.C) : tangent_cone_condition.D.corner_distance_structure (tangent_cone_condition.D.ul v) (tangent_cone_condition.choose_preimage_sub v) := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := tangent_cone_condition.hD
  refine ⟨w.twisted_module_map 1 (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v), update_composition_scalar_maps.d_map_loc_property tangent_cone_condition v, ?_,
    swap_decomposition_construction.swap_update_preserves_property K I.ok I.unit_interval_measure tangent_cone_condition.hD Λ (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v) (update_composition_scalar_maps.polynomial_y_is_valid tangent_cone_condition v)⟩
  show probability_x (fun o => w.twisted_module_map 1 (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v) o ≠ w.twisted_module_map 1 tangent_cone_condition.D.theta_automorphic_forms.X o + tangent_cone_condition.D.ul v * w.twisted_module_map 1 (tangent_cone_condition.D.theta_automorphic_forms.U (.inr ())) o) ≤ _
  rw [hXD, hUy]
  exact field_basis_repr_bounds.measure_nonvanishing_bound tangent_cone_condition v

theorem E_ul_v (v : tangent_cone_condition.C) : tangent_cone_condition.E.corner_distance_structure (tangent_cone_condition.D.ul v) (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 v) := by
  obtain ⟨-, -, hXE, -, -, h_extracted_2, -, -⟩ := tangent_cone_condition.hE
  have hK := weight_consistency_reindexing.under_injective_reindexing K reindexed_Q I.ok.2 pos I.curve_exponent_enumeration_injective
  refine ⟨w.twisted_module_map 1 (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v), update_composition_scalar_maps.d_map_loc_property tangent_cone_condition v, ?_,
    swap_decomposition_construction.swap_update_preserves_property K hK I.unit_interval_measure tangent_cone_condition.hE tangent_cone_condition.good_tuple_approx_2 (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v) (update_composition_scalar_maps.polynomial_y_is_valid tangent_cone_condition v)⟩
  show probability_x (fun o => w.twisted_module_map 1 (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v) o ≠ w.twisted_module_map 1 tangent_cone_condition.E.theta_automorphic_forms.X o + tangent_cone_condition.D.ul v * w.twisted_module_map 1 (tangent_cone_condition.E.theta_automorphic_forms.U (.inr ())) o) ≤ _
  rw [hXE, h_extracted_2]
  exact field_basis_repr_bounds.measure_nonvanishing_bound tangent_cone_condition v

theorem E_u_prime : tangent_cone_condition.E.swapped_covering_condition tangent_cone_condition.u' := by
  classical
  obtain ⟨hτ, -⟩ := tangent_cone_condition.hE
  have hK := weight_consistency_reindexing.under_injective_reindexing K reindexed_Q I.ok.2 pos I.curve_exponent_enumeration_injective
  have ha' := field_update_swap_composition.update_position_composes_with_swap pos I.curve_exponent_enumeration_injective α₀ x y I.pos_eq_x I.y_not_in_range σ (weight_function_from_K K)
  have ha'' : main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset (Function.update pos α₀ y) σ (weight_function_from_K K) =
      main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) ∘ Equiv.swap (x, σ) (y, σ) := by
    convert ha'
  have h := swap_decomposition_construction.entropy_bound_under_configuration_swap K hK I.unit_interval_measure tangent_cone_condition.hE ha'' tangent_cone_condition.swap_field
  unfold lattice_search_data.swapped_covering_condition
  rw [hτ]
  convert h
  rfl

theorem eval_eq_at_base_valuation_bounds_existence_2 (v : tangent_cone_condition.C) : norm_from_origin (w.field_map p (tangent_cone_condition.choose_preimage_sub v)) = norm_from_origin (w.field_map p (tangent_cone_condition.choose_preimage_sub tangent_cone_condition.D.c₀)) := by
  obtain ⟨g, hx, -⟩ := update_composition_scalar_maps.v_maps_are_scalar_multiples tangent_cone_condition v
  have h1 : norm_from_origin (w.field_map p (g • Λ.def_height_bounds_and_constructions_3 X)) = norm_from_origin (g • Λ.def_height_bounds_and_constructions_3 X) := (masking_structure.restriction_preserves_invariants _ _ _).2
  have h2 : norm_from_origin (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) = norm_from_origin (Λ.def_height_bounds_and_constructions_3 X) := (masking_structure.restriction_preserves_invariants _ _ _).2
  rw [hx, update_composition_scalar_maps.c0_equals_lambda tangent_cone_condition, h1, h2, interpolation_group_action.group_action_invariant_interpolation_group_action]

theorem eval_eq_at_base_valuation_bounds_existence_3 (v : tangent_cone_condition.C) : norm_from_origin (w.field_map p (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 v)) = norm_from_origin (w.field_map p (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 tangent_cone_condition.D.c₀)) := by
  obtain ⟨g, -, hu⟩ := update_composition_scalar_maps.v_maps_are_scalar_multiples tangent_cone_condition v
  have h1 : norm_from_origin (w.field_map p (g • tangent_cone_condition.good_tuple_approx_2.def_height_bounds_and_constructions_3 X)) = norm_from_origin (g • tangent_cone_condition.good_tuple_approx_2.def_height_bounds_and_constructions_3 X) := (masking_structure.restriction_preserves_invariants _ _ _).2
  have h2 : norm_from_origin (w.field_map p (tangent_cone_condition.good_tuple_approx_2.def_height_bounds_and_constructions_3 X)) = norm_from_origin (tangent_cone_condition.good_tuple_approx_2.def_height_bounds_and_constructions_3 X) := (masking_structure.restriction_preserves_invariants _ _ _).2
  rw [hu, update_composition_scalar_maps.c0_equals tangent_cone_condition, h1, h2, interpolation_group_action.group_action_invariant_interpolation_group_action]

theorem invariant_x (v : tangent_cone_condition.C) :
    inner_product_form (w.field_map p (tangent_cone_condition.choose_preimage_sub v)) (w.field_map p (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 v)) = inner_product_form (w.field_map p (tangent_cone_condition.choose_preimage_sub tangent_cone_condition.D.c₀)) (w.field_map p (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 tangent_cone_condition.D.c₀)) := by
  obtain ⟨g, hx, hu⟩ := update_composition_scalar_maps.v_maps_are_scalar_multiples tangent_cone_condition v
  have hr : ∀ z : w.W.M.F, w.field_map p (g • z) = g • w.field_map p z := fun z => masking_structure.restriction_commutes_with_map _ _ g z
  rw [hx, hu, update_composition_scalar_maps.c0_equals_lambda tangent_cone_condition, update_composition_scalar_maps.c0_equals tangent_cone_condition, hr, hr, smul_preserves_distance]

theorem c0_eq_lambda : tangent_cone_condition.choose_preimage_sub tangent_cone_condition.D.c₀ = Λ.def_height_bounds_and_constructions_3 X := by
  exact update_composition_scalar_maps.c0_equals_lambda tangent_cone_condition

theorem c0_eq_U_integral : tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 tangent_cone_condition.D.c₀ =
    K.U.combine_x (fun α => reindexed_Q (pos α)) (K.weak_norm_gives_coverage fun α => I.ok.2 (pos α)) fun α => X (pos α) := by
  rw [update_composition_scalar_maps.c0_equals tangent_cone_condition]
  exact tangent_cone_condition.proper_analytic_action_2 X (crt_finset_split_transfer.injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds reindexed_Q pos I.curve_exponent_enumeration_injective X I.unit_interval_measure)

theorem u_prime_eq_U_integral_updated : tangent_cone_condition.u' = K.U.combine_x (fun α => reindexed_Q (Function.update pos α₀ y α)) (K.weak_norm_gives_coverage fun α => I.ok.2 _)
    fun α => X (Function.update pos α₀ y α) := by
  exact tangent_cone_condition.swap_structure_field X (crt_finset_split_transfer.injective_reindexing_preserves_property_embedding_reindexing_and_numerical_bounds reindexed_Q _ (update_composition_scalar_maps.injective_update_outside_range_update_composition_scalar_maps I.curve_exponent_enumeration_injective I.y_not_in_range) X I.unit_interval_measure)

end swap_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
