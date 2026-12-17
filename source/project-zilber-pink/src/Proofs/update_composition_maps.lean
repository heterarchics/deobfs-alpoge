module
public import Proofs.interpolation_swap_structure
public import Proofs.interpolation_group_action
public import Proofs.independent_family_restriction
public import Proofs.field_encoding_injectivity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.update_composition_scalar_maps

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
  additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation}
  {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (shift_le_out : swap_structure I sigma_or_identity)

theorem exists_g_update_composition (v : shift_le_out.C) : ∃ g : equiv_relabeling_as_monodromy_matrix, ∀ γ, loc_action g (X γ) = Function.update X x (shift_le_out.D.def_height_bounds_and_constructions_4 v) γ := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := shift_le_out.hD
  obtain ⟨g, hg1, hg2⟩ := interpolation_group_action.exists_gluon_element w X I.equiv_extension_preserves_injectivity I.hxy (shift_le_out.D.ul v)
  refine ⟨g, fun γ => ?_⟩
  rcases eq_or_ne γ x with rfl | hγ
  · rw [Function.update_self, hg1]
    (simp only [field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_4, field_construction_data_main_existence_theorem_3.Y, hXD, hUy]) <;> rfl
  · rw [Function.update_of_ne hγ, hg2 γ hγ]

theorem polynomial_y_is_valid (v : shift_le_out.C) : proper_analytic_action_data (shift_le_out.D.def_height_bounds_and_constructions_4 v) := by
  obtain ⟨g, hg⟩ := exists_g_update_composition shift_le_out v
  have h := proper_analytic_action_data.loc_action (interpolation_group_action.value_independence w X I.equiv_extension_preserves_injectivity x) g
  rwa [hg, Function.update_self] at h

theorem d_map_loc_property (v : shift_le_out.C) : Loc (w.twisted_module_map 1 (shift_le_out.D.def_height_bounds_and_constructions_4 v)) := (polynomial_y_is_valid shift_le_out v).1.comp (inv_apply_2 (w.ext_galois_basis 1))

theorem v_maps_are_scalar_multiples (v : shift_le_out.C) : ∃ g : equiv_relabeling_as_monodromy_matrix, shift_le_out.ghost_component_from_witt v = g • Λ.scaled_y0 X ∧ shift_le_out.U_linearity v = g • shift_le_out.good_tuple_approx.scaled_y0 X := by
  obtain ⟨g, hg⟩ := exists_g_update_composition shift_le_out v
  exact ⟨g, (gluon_element_construction.m_smul_in_image Λ X _ (interpolation_group_action.value_independence w X I.equiv_extension_preserves_injectivity) g hg).symm,
    (gluon_element_construction.m_smul_in_image shift_le_out.good_tuple_approx X _ (interpolation_group_action.value_independence w X I.equiv_extension_preserves_injectivity) g hg).symm⟩

theorem d_map_c0_equals_X_x : shift_le_out.D.def_height_bounds_and_constructions_4 shift_le_out.D.c₀ = X x := by
  obtain ⟨-, -, hXD, -⟩ := shift_le_out.hD
  funext o
  simp [field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_4, shift_le_out.D.ul_c0_eq_zero, hXD, add_basis_repr_to_zmod, additive_combinatorics_sieve.Field.encode_zero_field_valuation_galois]

theorem c0_equals_lambda : shift_le_out.ghost_component_from_witt shift_le_out.D.c₀ = Λ.scaled_y0 X := by
  unfold swap_structure.ghost_component_from_witt
  rw [d_map_c0_equals_X_x, Function.update_eq_self]

theorem c0_equals : shift_le_out.U_linearity shift_le_out.D.c₀ = shift_le_out.good_tuple_approx.scaled_y0 X := by
  unfold swap_structure.U_linearity
  rw [d_map_c0_equals_X_x, Function.update_eq_self]

theorem injective_update_outside_range_update_composition_scalar_maps (hpos : Function.Injective pos) (hy : y ∉ Set.range pos) :
    Function.Injective (Function.update pos α₀ y) := by
  intro a b hab
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
    exact absurd ⟨b, hab.symm⟩ hy
  · rw [hb, Function.update_of_ne ha, Function.update_self] at hab
    exact absurd ⟨a, hab⟩ hy
  · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
    exact hpos hab

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.update_composition_scalar_maps
