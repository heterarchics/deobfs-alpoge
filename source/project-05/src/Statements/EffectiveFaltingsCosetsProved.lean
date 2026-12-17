import Statements.EffectiveFaltingsCosets
import Proofs.height_bound_abelian_variety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace vojta_inequality_constants

theorem szpiro_corollaries_definitions_match :
    @EffectiveFaltingsCosets.AbelianSetting.Algebraic = @_root_.abelian_variety_computability.integral_log_derivative ∧
    @EffectiveFaltingsCosets.AbelianSetting.Ground = @_root_.abelian_variety_computability.intermediate_field_Q_abelian_variety_classification ∧
    @EffectiveFaltingsCosets.AbelianSetting.specMap = @_root_.abelian_variety_computability.spec_map_of_ring_hom_abelian_variety_computability ∧
    @EffectiveFaltingsCosets.AbelianSetting.value = @_root_.abelian_variety_computability.gen_element_of_index_schanuel_main_existence ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence ∧
    @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant ∧
    @EffectiveFaltingsCosets.Arithmetic.AmpleCotangent.Tangent = @_root_.bounded_height_framework.effective_nullstellensatz_projective.trivial_square_zero_spec ∧
    @EffectiveFaltingsCosets.Corollaries.GeneratedCotangent.specialise = @_root_.valuation_height_bounds_4.derivations_and_power_series_independence.main_theorem_41 ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Homogeneous = @_root_.valuation_height_bounds_4.derivation_height_main.aeval_scaling_coefficients ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Interior = @_root_.valuation_height_bounds_4.derivation_height_main.has_empty_index ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.logValue = @_root_.valuation_height_bounds_4.derivation_height_main.ratio_expression ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.Sized = @_root_.valuation_height_bounds_4.derivation_height_main.field_extension_data ∧
    @EffectiveFaltingsCosets.Corollaries.LogCotangent.coeffHeight = @_root_.valuation_height_bounds_4.derivation_height_main.polynomial_log_height :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev abelian_variety_to_external_vojta_inequality_constants {K : Type} [Field K] (A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K) :
    _root_.abelian_variety_computability.proper_integral_group_scheme K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev external_to_abelian_variety_vojta_inequality_constants {K : Type} [Field K] (A : _root_.abelian_variety_computability.proper_integral_group_scheme K) :
    EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev internal_chart_to_external {K : EffectiveFaltingsCosets.AbelianSetting.Ground} {A : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.abelian_variety_computability.proper_integral_group_scheme.chart_data_matrix_quadratic_forms (K := K) (abelian_variety_to_external_vojta_inequality_constants A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev external_chart_to_internal {K : _root_.abelian_variety_computability.intermediate_field_Q_abelian_variety_classification} {A : _root_.abelian_variety_computability.proper_integral_group_scheme K} {m : ℕ}
    (c : A.chart_data_matrix_quadratic_forms m) : EffectiveFaltingsCosets.AbelianSetting.AbelianVariety.Charts (K := K) (external_to_abelian_variety_vojta_inequality_constants A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.chosen_section_at_j_is_one, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev log_forms_to_external {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ) : _root_.valuation_height_bounds_4.derivation_height_main.gluing_data_structure_derivation_height_main ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.radial, ω.glue⟩

abbrev group_law_to_external {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ} (G : ω.GroupLaw) : _root_.valuation_height_bounds_4.derivation_height_main.gluing_data_structure_derivation_height_main.group_structure_data (log_forms_to_external ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

abbrev external_log_forms_to_internal {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : _root_.valuation_height_bounds_4.derivation_height_main.gluing_data_structure_derivation_height_main ρ) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms ρ :=
  ⟨ω.M, ω.g, ω.c, ω.Λ, ω.homogeneous, ω.unit, ω.kind_one_indicator, ω.glue⟩

abbrev external_group_law_to_internal {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : _root_.valuation_height_bounds_4.derivation_height_main.gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) : EffectiveFaltingsCosets.Corollaries.LogCotangent.LogForms.GroupLaw (external_log_forms_to_internal ω) :=
  ⟨G.group, G.n, G.law, G.complete, G.sound, G.invariant⟩

theorem f_is_additive :
    EffectiveFaltingsCosets.AbelianSetting.AdditionLawsExist ↔ _root_.abelian_variety_computability.cone_existence_property_abelian_variety_computability := by
  constructor
  · intro h K choice_I2_lower_bound A r c
    exact @h K choice_I2_lower_bound (external_to_abelian_variety_vojta_inequality_constants A) r (external_chart_to_internal c)
  · intro h K choice_I2_lower_bound A r c
    exact @h K choice_I2_lower_bound (abelian_variety_to_external_vojta_inequality_constants A) r (internal_chart_to_external c)

theorem off_cosets_with_iff_root_predicate (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a B ↔ _root_.abelian_variety_computability.height_bound_statement_abelian_variety_computability a B := by
  constructor
  · intro h g K choice_I2_lower_bound A r c
    exact @h g K choice_I2_lower_bound (external_to_abelian_variety_vojta_inequality_constants A) r (external_chart_to_internal c)
  · intro h g K choice_I2_lower_bound A r c
    exact @h g K choice_I2_lower_bound (abelian_variety_to_external_vojta_inequality_constants A) r (internal_chart_to_external c)

open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_4.derivation_height_main bounded_height_framework.recursive_bound_theorems.derivation_height_main in
theorem off_cosets_with_diagonal_iff (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.AbelianSetting.OffCosetsWith a fun g d => a (g + d)) ↔ _root_.abelian_variety_computability.height_bound_statement_abelian_variety_computability a (shifted_bound_function_algebraic_independence_bounding a) :=
  vojta_inequality_constants.off_cosets_with_iff_root_predicate a _

theorem uniform (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a B ↔ _root_.valuation_height_bounds_4.derivation_height_main.height_bound_property_derivation_height_main_3 a B := by
  constructor
  · intro h g k choice_I2_lower_bound choice_alpha_exponential_bound r ι ι' choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 ρ hρ ω G
    exact @h g k choice_I2_lower_bound choice_alpha_exponential_bound r ι ι' choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 ρ hρ (external_log_forms_to_internal ω) (external_group_law_to_internal G)
  · intro h g k choice_I2_lower_bound choice_alpha_exponential_bound r ι ι' choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 ρ hρ ω G
    exact @h g k choice_I2_lower_bound choice_alpha_exponential_bound r ι ι' choice_lower_bound choice_K_times_bound_choice_cardinality_bounds_2 ρ hρ (log_forms_to_external ω) (group_law_to_external G)

open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_4.derivation_height_main bounded_height_framework.recursive_bound_theorems.derivation_height_main in
theorem shifted_bound_cosets_uniform_equivalence (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetsUniform a fun g d => a (g + d)) ↔ _root_.valuation_height_bounds_4.derivation_height_main.height_bound_property_derivation_height_main_3 a (shifted_bound_function_algebraic_independence_bounding a) :=
  vojta_inequality_constants.uniform a _

theorem list (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a B ↔ _root_.valuation_height_bounds_4.derivation_height_main.height_bound_main_property a B := by
  constructor
  · intro h g k choice_I2_lower_bound choice_alpha_exponential_bound θ r ι ι' choice_lower_bound ρ hρ ω G
    exact @h g k choice_I2_lower_bound choice_alpha_exponential_bound θ r ι ι' choice_lower_bound ρ hρ (external_log_forms_to_internal ω) (external_group_law_to_internal G)
  · intro h g k choice_I2_lower_bound choice_alpha_exponential_bound θ r ι ι' choice_lower_bound ρ hρ ω G
    exact @h g k choice_I2_lower_bound choice_alpha_exponential_bound θ r ι ι' choice_lower_bound ρ hρ (log_forms_to_external ω) (group_law_to_external G)

open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.sharp_mordell_instances valuation_height_bounds_4.derivation_height_main bounded_height_framework.recursive_bound_theorems.derivation_height_main in
theorem listSum (a : ℕ → ℕ) :
    (EffectiveFaltingsCosets.Corollaries.LogCotangent.CosetListWith a fun g d => a (g + d)) ↔ _root_.valuation_height_bounds_4.derivation_height_main.height_bound_main_property a (shifted_bound_function_algebraic_independence_bounding a) :=
  vojta_inequality_constants.list a _

theorem constant_tuple_size_eq_opaque : @EffectiveFaltingsCosets.Arithmetic.ConstantTuple.constantSizeC = @_root_.bounded_height_framework.hilbert_nullstellensatz_core.tower_height := rfl

theorem comparison_constant_eq_opaque : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstant = @_root_.bounded_height_framework.E.pair_correlation_complexity.comparison_constant_equals_reference := rfl

theorem comparison_constant_diagonal_eq_opaque : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal = @_root_.bounded_height_framework.E.pair_correlation_complexity.diagonal_complexity := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.ConstantFamily.comparisonConstantDiagonal _root_.bounded_height_framework.E.pair_correlation_complexity.diagonal_complexity
  rw [comparison_constant_eq_opaque]

theorem auxiliary_constant_eq_opaque : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.auxiliaryConstant = @_root_.bounded_height_framework.E.auxiliary_constant_equals_reference := rfl

theorem constant_m_eq_opaque : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantM = @_root_.bounded_height_framework.E.composite_bound_p := rfl

theorem constant_c_eq_opaque : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC = @_root_.bounded_height_framework.E.constant_c_equals_reference := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantC _root_.bounded_height_framework.E.constant_c_equals_reference
  rw [constant_tuple_size_eq_opaque]

theorem constant_h_identified_value : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantH = @_root_.bounded_height_framework.E.squared_polynomial_bound := rfl

theorem derivative_constant_identified_value : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant = @_root_.bounded_height_framework.E.triple_composition_bound := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.derivativeConstant _root_.bounded_height_framework.E.triple_composition_bound
  rw [constant_h_identified_value, constant_c_eq_opaque, constant_m_eq_opaque]

theorem constant_zero_identified_value : @EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero = @_root_.bounded_height_framework.E.e_base_sequence := by
  delta EffectiveFaltingsCosets.Arithmetic.BoundConstants.constantZero _root_.bounded_height_framework.E.e_base_sequence
  rw [derivative_constant_identified_value, comparison_constant_diagonal_eq_opaque, auxiliary_constant_eq_opaque]

theorem primitive_element_constant_identified_value : @EffectiveFaltingsCosets.Arithmetic.primitiveElementConstant = @_root_.bounded_height_framework.primitive_element_constant_eq := rfl

theorem norm_form_constant_identified_value : @EffectiveFaltingsCosets.Arithmetic.normFormConstant = @_root_.bounded_height_framework.norm_form_constant_eq := rfl

theorem c_rel_constant_identified_value : @EffectiveFaltingsCosets.Arithmetic.cRel = @_root_.bounded_height_framework.mixed_degree_bound_bounded_height_framework := rfl

theorem block_size_identified_value : @EffectiveFaltingsCosets.Arithmetic.blockSize = @_root_.bounded_height_framework.block_size_eq := by
  delta EffectiveFaltingsCosets.Arithmetic.blockSize _root_.bounded_height_framework.block_size_eq
  rw [c_rel_constant_identified_value, norm_form_constant_identified_value, primitive_element_constant_identified_value]

theorem jump_equals_explicit_value : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition := rfl

theorem base_bound_equals_explicit_value : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.baseBound = @_root_.bounded_height_framework.V.algebraic_independence_bounding.tower_bound_function_algebraic_independence_bounding := rfl

theorem vojta_bound_equals_explicit_value : @EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound = @_root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_tower_bound_algebraic_independence_bounding := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaInequality.EffectiveForm.vojtaBound _root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_tower_bound_algebraic_independence_bounding
  rw [jump_equals_explicit_value, base_bound_equals_explicit_value]

theorem vojta_const_equals_explicit_value : @EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst = @_root_.bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance := by
  delta EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst _root_.bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance
  rw [vojta_bound_equals_explicit_value, constant_zero_identified_value, block_size_identified_value]

theorem explicit_vojta_iff_conditions : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst ↔
    ((∀ j : ℕ, Computable (_root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] _root_.bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance)) ∧
      (type_of% @_root_.bounded_height_framework.iterate_ackermann_properties.prodLift_x) ∧
      (type_of% @_root_.abelian_variety_computability.cone_existence_property_holds) ∧
      (type_of% @_root_.abelian_variety_computability.height_bound_statement_for_5th_iterate) ∧
      (type_of% @_root_.bounded_height_framework.recursive_bound_theorems.derivation_height_main.height_bound_property_for_4th_iterate) ∧
      (type_of% @_root_.bounded_height_framework.recursive_bound_theorems.derivation_height_main.sixth_iterate_satisfies_height_relation)) := by
  rw [vojta_const_equals_explicit_value]
  unfold EffectiveFaltingsCosets.ExplicitWith
  rw [jump_equals_explicit_value, f_is_additive, off_cosets_with_diagonal_iff (_root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[5] _root_.bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance),
    shifted_bound_cosets_uniform_equivalence (_root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[4] _root_.bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance), listSum (_root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[6] _root_.bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance)]

theorem ackermann_bounds_iff_conditions : EffectiveFaltingsCosets.AckermannBounds ↔
    ((type_of% @_root_.abelian_variety_computability.ackermann17_additive_height_bound) ∧
      (type_of% @_root_.bounded_height_framework.recursive_bound_theorems.derivation_height_main.ackermann18_additive_height_bound)) := by
  unfold EffectiveFaltingsCosets.AckermannBounds
  rw [off_cosets_with_iff_root_predicate, list]

theorem cut (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) :
    EffectiveFaltingsCosets.AbelianSetting.OffCutCosetsWith a B e ↔ _root_.abelian_variety_computability.main_height_bound_property_abelian_variety_computability a B e := by
  constructor
  · intro h g K choice_I2_lower_bound A r c
    exact @h g K choice_I2_lower_bound (external_to_abelian_variety_vojta_inequality_constants A) r (external_chart_to_internal c)
  · intro h g K choice_I2_lower_bound A r c
    exact @h g K choice_I2_lower_bound (abelian_variety_to_external_vojta_inequality_constants A) r (internal_chart_to_external c)

theorem cut_out_in_weight_iff : EffectiveFaltingsCosets.CutOutInWeight ↔ (type_of% @_root_.abelian_variety_computability.height_bound_with_ackermann) := by
  unfold EffectiveFaltingsCosets.CutOutInWeight
  rw [vojta_inequality_constants.cut]

theorem T_r_determine_point : EffectiveFaltingsCosets.Statement ↔
    (((∀ j : ℕ, Computable (_root_.bounded_height_framework.V.algebraic_independence_bounding.iterated_99_composition^[j] _root_.bounded_height_framework.sharp_mordell_instances.defined_nat_function_instance)) ∧
      (type_of% @_root_.bounded_height_framework.iterate_ackermann_properties.prodLift_x) ∧
      (type_of% @_root_.abelian_variety_computability.cone_existence_property_holds) ∧
      (type_of% @_root_.abelian_variety_computability.height_bound_statement_for_5th_iterate) ∧
      (type_of% @_root_.bounded_height_framework.recursive_bound_theorems.derivation_height_main.height_bound_property_for_4th_iterate) ∧
      (type_of% @_root_.bounded_height_framework.recursive_bound_theorems.derivation_height_main.sixth_iterate_satisfies_height_relation)) ∧
      ((type_of% @_root_.abelian_variety_computability.ackermann17_additive_height_bound) ∧
      (type_of% @_root_.bounded_height_framework.recursive_bound_theorems.derivation_height_main.ackermann18_additive_height_bound)) ∧
      (type_of% @_root_.abelian_variety_computability.height_bound_with_ackermann)) :=
  and_congr explicit_vojta_iff_conditions (and_congr ackermann_bounds_iff_conditions cut_out_in_weight_iff)

theorem vojta_constant_is_explicit : EffectiveFaltingsCosets.ExplicitWith EffectiveFaltingsCosets.Arithmetic.VojtaEffective.vojtaConst :=
  explicit_vojta_iff_conditions.mpr ⟨fun j => (_root_.bounded_height_framework.recursive_bound_theorems.derivation_height_main.iterate_computability j).1,
    @_root_.bounded_height_framework.iterate_ackermann_properties.prodLift_x,
    @_root_.abelian_variety_computability.cone_existence_property_holds,
    @_root_.abelian_variety_computability.height_bound_statement_for_5th_iterate,
    @_root_.bounded_height_framework.recursive_bound_theorems.derivation_height_main.height_bound_property_for_4th_iterate,
    @_root_.bounded_height_framework.recursive_bound_theorems.derivation_height_main.sixth_iterate_satisfies_height_relation⟩

theorem ackermann_bounds_hold : EffectiveFaltingsCosets.AckermannBounds :=
  ackermann_bounds_iff_conditions.mpr ⟨_root_.abelian_variety_computability.ackermann17_additive_height_bound, _root_.bounded_height_framework.recursive_bound_theorems.derivation_height_main.ackermann18_additive_height_bound⟩

theorem effective_faltings_cosets_cut_out_in_weight : EffectiveFaltingsCosets.CutOutInWeight :=
  cut_out_in_weight_iff.mpr _root_.abelian_variety_computability.height_bound_with_ackermann

theorem with_forms_holds : EffectiveFaltingsCosets.Statement :=
  ⟨vojta_constant_is_explicit, ackermann_bounds_hold, effective_faltings_cosets_cut_out_in_weight⟩

end vojta_inequality_constants

end
