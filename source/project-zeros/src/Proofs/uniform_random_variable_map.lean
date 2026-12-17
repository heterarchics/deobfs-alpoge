module
public import Proofs.interpolation_swap_structure
public import Proofs.interpolation_group_action
public import Proofs.independent_family_restrict
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_structure.update_composition_scalar_maps

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
  additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
  {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (tangent_cone_condition : swap_structure I sigma_or_identity)

theorem exists_g_update_composition (v : tangent_cone_condition.C) : ∃ g : equiv_relabeling_as_monodromy_matrix, ∀ γ, loc_action g (X γ) = Function.update X x (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v) γ := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := tangent_cone_condition.hD
  obtain ⟨g, hg1, hg2⟩ := interpolation_group_action.exists_gluon_element w X I.unit_interval_measure I.hxy (tangent_cone_condition.D.ul v)
  refine ⟨g, fun γ => ?_⟩
  rcases eq_or_ne γ x with rfl | hγ
  · rw [Function.update_self, hg1]
    (simp only [lattice_search_data.def_height_bounds_and_constructions_4, lattice_search_data.Y, hXD, hUy]) <;> rfl
  · rw [Function.update_of_ne hγ, hg2 γ hγ]

theorem polynomial_y_is_valid (v : tangent_cone_condition.C) : uniform_random_variable (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v) := by
  obtain ⟨g, hg⟩ := exists_g_update_composition tangent_cone_condition v
  have h := uniform_random_variable.loc_action (interpolation_group_action.value_independence w X I.unit_interval_measure x) g
  rwa [hg, Function.update_self] at h

theorem d_map_loc_property (v : tangent_cone_condition.C) : Loc (w.twisted_module_map 1 (tangent_cone_condition.D.def_height_bounds_and_constructions_4 v)) := (polynomial_y_is_valid tangent_cone_condition v).1.comp (lift_vec_to_O (w.basis_poly_term 1))

theorem v_maps_are_scalar_multiples (v : tangent_cone_condition.C) : ∃ g : equiv_relabeling_as_monodromy_matrix, tangent_cone_condition.choose_preimage_sub v = g • Λ.def_height_bounds_and_constructions_3 X ∧ tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 v = g • tangent_cone_condition.good_tuple_approx_2.def_height_bounds_and_constructions_3 X := by
  obtain ⟨g, hg⟩ := exists_g_update_composition tangent_cone_condition v
  exact ⟨g, (gluon_element_construction.equivariance_of_gluon_element_construction Λ X _ (interpolation_group_action.value_independence w X I.unit_interval_measure) g hg).symm,
    (gluon_element_construction.equivariance_of_gluon_element_construction tangent_cone_condition.good_tuple_approx_2 X _ (interpolation_group_action.value_independence w X I.unit_interval_measure) g hg).symm⟩

theorem d_map_c0_equals_X_x : tangent_cone_condition.D.def_height_bounds_and_constructions_4 tangent_cone_condition.D.c₀ = X x := by
  obtain ⟨-, -, hXD, -⟩ := tangent_cone_condition.hD
  funext o
  simp [lattice_search_data.def_height_bounds_and_constructions_4, tangent_cone_condition.D.ul_c0_eq_zero, hXD, add_basis_repr_to_zmod, additive_combinatorics_sieve.Field.encode_zero_field_valuation_galois]

theorem c0_equals_lambda : tangent_cone_condition.choose_preimage_sub tangent_cone_condition.D.c₀ = Λ.def_height_bounds_and_constructions_3 X := by
  unfold swap_structure.choose_preimage_sub
  rw [d_map_c0_equals_X_x, Function.update_eq_self]

theorem c0_equals : tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 tangent_cone_condition.D.c₀ = tangent_cone_condition.good_tuple_approx_2.def_height_bounds_and_constructions_3 X := by
  unfold swap_structure.updated_factorization_valuation_bounds_existence_3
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
