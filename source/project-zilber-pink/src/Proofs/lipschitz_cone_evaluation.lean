module
public import Proofs.interpolation_swap_structure
public import Proofs.update_composition_maps
public import Proofs.basis_repr_measure_bound
public import Proofs.weight_consistency_reindex
public import Proofs.injective_map_swap_composition
public import Proofs.vojta_integral_functional

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace swap_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation}
  {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (shift_le_out : swap_structure I sigma_or_identity)

theorem D_ul_v (v : shift_le_out.C) : shift_le_out.D.witt_congruence_pair (shift_le_out.D.ul v) (shift_le_out.ghost_component_from_witt v) := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := shift_le_out.hD
  refine ⟨w.twisted_module_map 1 (shift_le_out.D.def_height_bounds_and_constructions_4 v), update_composition_scalar_maps.d_map_loc_property shift_le_out v, ?_,
    swap_decomposition_construction.swap_update_preserves_property K I.ok I.equiv_extension_preserves_injectivity shift_le_out.hD Λ (shift_le_out.D.def_height_bounds_and_constructions_4 v) (update_composition_scalar_maps.polynomial_y_is_valid shift_le_out v)⟩
  show probability_x (fun o => w.twisted_module_map 1 (shift_le_out.D.def_height_bounds_and_constructions_4 v) o ≠ w.twisted_module_map 1 shift_le_out.D.signed_divisors.X o + shift_le_out.D.ul v * w.twisted_module_map 1 (shift_le_out.D.signed_divisors.U (.inr ())) o) ≤ _
  rw [hXD, hUy]
  exact field_basis_repr_bounds.measure_nonvanishing_bound shift_le_out v

theorem E_ul_v (v : shift_le_out.C) : shift_le_out.E.witt_congruence_pair (shift_le_out.D.ul v) (shift_le_out.U_linearity v) := by
  obtain ⟨-, -, hXE, -, -, h_extracted_3, -, -⟩ := shift_le_out.hE
  have hK := weight_consistency_reindexing.under_injective_reindexing K algebraic_closure_Q_in_C I.ok.2 pos I.curve_exponent_enumeration_injective
  refine ⟨w.twisted_module_map 1 (shift_le_out.D.def_height_bounds_and_constructions_4 v), update_composition_scalar_maps.d_map_loc_property shift_le_out v, ?_,
    swap_decomposition_construction.swap_update_preserves_property K hK I.equiv_extension_preserves_injectivity shift_le_out.hE shift_le_out.good_tuple_approx (shift_le_out.D.def_height_bounds_and_constructions_4 v) (update_composition_scalar_maps.polynomial_y_is_valid shift_le_out v)⟩
  show probability_x (fun o => w.twisted_module_map 1 (shift_le_out.D.def_height_bounds_and_constructions_4 v) o ≠ w.twisted_module_map 1 shift_le_out.E.signed_divisors.X o + shift_le_out.D.ul v * w.twisted_module_map 1 (shift_le_out.E.signed_divisors.U (.inr ())) o) ≤ _
  rw [hXE, h_extracted_3]
  exact field_basis_repr_bounds.measure_nonvanishing_bound shift_le_out v

theorem E_u_prime : shift_le_out.E.swapped_valuation_condition shift_le_out.u' := by
  classical
  obtain ⟨hτ, -⟩ := shift_le_out.hE
  have hK := weight_consistency_reindexing.under_injective_reindexing K algebraic_closure_Q_in_C I.ok.2 pos I.curve_exponent_enumeration_injective
  have ha' := field_update_swap_composition.update_position_composes_with_swap pos I.curve_exponent_enumeration_injective α₀ x y I.pos_eq_x I.y_not_in_range σ (weight_function_from_K K)
  have ha'' : main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset (Function.update pos α₀ y) σ (weight_function_from_K K) =
      main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K) ∘ Equiv.swap (x, σ) (y, σ) := by
    convert ha'
  have h := swap_decomposition_construction.entropy_bound_under_configuration_swap K hK I.equiv_extension_preserves_injectivity shift_le_out.hE ha'' shift_le_out.swap_field
  unfold field_construction_data_main_existence_theorem_3.swapped_valuation_condition
  rw [hτ]
  convert h
  rfl

theorem eval_eq_at_base_valuation_bounds_existence_2 (v : shift_le_out.C) : p_adic_norm_formula (w.field_map p (shift_le_out.ghost_component_from_witt v)) = p_adic_norm_formula (w.field_map p (shift_le_out.ghost_component_from_witt shift_le_out.D.c₀)) := by
  obtain ⟨g, hx, -⟩ := update_composition_scalar_maps.v_maps_are_scalar_multiples shift_le_out v
  have h1 : p_adic_norm_formula (w.field_map p (g • Λ.scaled_y0 X)) = p_adic_norm_formula (g • Λ.scaled_y0 X) := (masking_structure.map_preserves_lattice_configuration_box_element_3 _ _ _).2
  have h2 : p_adic_norm_formula (w.field_map p (Λ.scaled_y0 X)) = p_adic_norm_formula (Λ.scaled_y0 X) := (masking_structure.map_preserves_lattice_configuration_box_element_3 _ _ _).2
  rw [hx, update_composition_scalar_maps.c0_equals_lambda shift_le_out, h1, h2, interpolation_group_action.group_action_invariant_interpolation_group_action]

theorem eval_eq_at_base_valuation_bounds_existence_3 (v : shift_le_out.C) : p_adic_norm_formula (w.field_map p (shift_le_out.U_linearity v)) = p_adic_norm_formula (w.field_map p (shift_le_out.U_linearity shift_le_out.D.c₀)) := by
  obtain ⟨g, -, hu⟩ := update_composition_scalar_maps.v_maps_are_scalar_multiples shift_le_out v
  have h1 : p_adic_norm_formula (w.field_map p (g • shift_le_out.good_tuple_approx.scaled_y0 X)) = p_adic_norm_formula (g • shift_le_out.good_tuple_approx.scaled_y0 X) := (masking_structure.map_preserves_lattice_configuration_box_element_3 _ _ _).2
  have h2 : p_adic_norm_formula (w.field_map p (shift_le_out.good_tuple_approx.scaled_y0 X)) = p_adic_norm_formula (shift_le_out.good_tuple_approx.scaled_y0 X) := (masking_structure.map_preserves_lattice_configuration_box_element_3 _ _ _).2
  rw [hu, update_composition_scalar_maps.c0_equals shift_le_out, h1, h2, interpolation_group_action.group_action_invariant_interpolation_group_action]

theorem invariant_2 (v : shift_le_out.C) :
    fin_sum_inclusion (w.field_map p (shift_le_out.ghost_component_from_witt v)) (w.field_map p (shift_le_out.U_linearity v)) = fin_sum_inclusion (w.field_map p (shift_le_out.ghost_component_from_witt shift_le_out.D.c₀)) (w.field_map p (shift_le_out.U_linearity shift_le_out.D.c₀)) := by
  obtain ⟨g, hx, hu⟩ := update_composition_scalar_maps.v_maps_are_scalar_multiples shift_le_out v
  have hr : ∀ z : w.W.M.F, w.field_map p (g • z) = g • w.field_map p z := fun z => masking_structure.restriction_commutes_with_map _ _ g z
  rw [hx, hu, update_composition_scalar_maps.c0_equals_lambda shift_le_out, update_composition_scalar_maps.c0_equals shift_le_out, hr, hr, smul_preserves_distance]

theorem c0_eq_lambda : shift_le_out.ghost_component_from_witt shift_le_out.D.c₀ = Λ.scaled_y0 X := by
  exact update_composition_scalar_maps.c0_equals_lambda shift_le_out

theorem c0_eq_U_integral : shift_le_out.U_linearity shift_le_out.D.c₀ =
    K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) (K.weak_norm_gives_coverage fun α => I.ok.2 (pos α)) fun α => X (pos α) := by
  rw [update_composition_scalar_maps.c0_equals shift_le_out]
  exact shift_le_out.proper_analytic_action X (crt_finset_split_transfer.independent_family_composition algebraic_closure_Q_in_C pos I.curve_exponent_enumeration_injective X I.equiv_extension_preserves_injectivity)

theorem u_prime_eq_U_integral_updated : shift_le_out.u' = K.U.combine_2 (fun α => algebraic_closure_Q_in_C (Function.update pos α₀ y α)) (K.weak_norm_gives_coverage fun α => I.ok.2 _)
    fun α => X (Function.update pos α₀ y α) := by
  exact shift_le_out.swap_structure_field X (crt_finset_split_transfer.independent_family_composition algebraic_closure_Q_in_C _ (update_composition_scalar_maps.injective_update_outside_range_update_composition_scalar_maps I.curve_exponent_enumeration_injective I.y_not_in_range) X I.equiv_extension_preserves_injectivity)

end swap_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
