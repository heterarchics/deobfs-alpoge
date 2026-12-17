import Statements.SzpiroConjectureSharp
import Proofs.weierstrass_curve_height

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem tower_eq_sub_fin.szpiro_abc_tower_equals_reference : @SzpiroConjectureSharp.AbcStatement.tower = @_root_.diophantine_approximation_height_bounds.sub_fin_succ := rfl

theorem tower_eq_sub_fin.szpiro_conductor_count_properties :
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.divisibility_conditions ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.p_divides_a3_a4_a6_b2 ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.cubicDisc = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.weierstrass_discriminant_expr ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.HasStarOrders = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.type_n_condition ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.nondivisibility_condition_n ∧
    @SzpiroConjectureSharp.Corollaries.ConductorCount.IsModelOf = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.isomorphic_over_q_p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tower_eq_sub_fin.szpiro_sharp_two_cubic_corollary_value : @SzpiroConjectureSharp.Corollaries.twoCubic = @_root_.valuation_height_bounds_4.weierstrass_cubic_polynomial := rfl

theorem tower_eq_sub_fin.szpiro_sharp_curve_area_corollary_value : @SzpiroConjectureSharp.Corollaries.curveArea = @_root_.valuation_height_bounds_4.complex_archimedean_height_factor := rfl

theorem tower_eq_sub_fin.szpiro_sharp_faltings_height_int_corollary_value : @SzpiroConjectureSharp.Corollaries.faltingsHeightInt = @_root_.valuation_height_bounds_4.integral_height_integer_curve := rfl

theorem tower_eq_sub_fin.szpiro_sharp_nonsingular_points_corollary_value : @SzpiroConjectureSharp.Corollaries.nonsingularPoints = @_root_.valuation_height_bounds_4.non_nonsingular_reduction_points := rfl

theorem tower_eq_sub_fin.local_index_eq : @SzpiroConjectureSharp.Corollaries.localIndex = @_root_.valuation_height_bounds_4.conductor_exponent_at_p := rfl

theorem tower_eq_sub_fin.tamagawa_product_eq : @SzpiroConjectureSharp.Corollaries.tamagawaProduct = @_root_.valuation_height_bounds_4.conductor_product := rfl

theorem tower_eq_sub_fin.is_globally_minimal_eq : @SzpiroConjectureSharp.Corollaries.IsGloballyMinimal = @_root_.valuation_height_bounds_4.minimal_discriminant := rfl

theorem tower_eq_sub_fin.size_root_eq : @SzpiroConjectureSharp.Corollaries.sizeRoot = @_root_.valuation_height_bounds_4.height_bound_expression_valuation_height_bounds_5 := rfl

theorem tower_eq_sub_fin.integer_constant_eq : @SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.bounded_height_framework.growth_bound_monotonicity.helper_fn_n := by
  funext n
  unfold SzpiroConjectureSharp.Arithmetic.ExplicitConstantsForm.integerConstant _root_.bounded_height_framework.growth_bound_monotonicity.helper_fn_n
  rw [tower_eq_sub_fin.szpiro_abc_tower_equals_reference]

theorem tower_eq_sub_fin.conductor_count_ogg_values_eq : @SzpiroConjectureSharp.Corollaries.ConductorCount.oggValues = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.conductor_candidate_set := by
  funext p _ E
  ext f
  constructor
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.kodaira_type.kodaira_type_n n, h1, h2, h3⟩
    · exact ⟨W, _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.kodaira_type.ctor_kodaira_type, h1, h2, h3⟩
    · exact ⟨W, _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.kodaira_type.kodaira_type_2, h1, h2, h3⟩
    · exact ⟨W, _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.kodaira_type.ctor_variant, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.kodaira_type.kodaira_type_n_2 0, h1, h2, h3⟩
      | succ n => exact ⟨W, _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.kodaira_type.kodaira_type_n_2 (n + 1), h1, h2, h3⟩
    · exact ⟨W, _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.kodaira_type.kodaira_type_ctor, h1, h2, h3⟩
    · exact ⟨W, _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.kodaira_type.kodaira_type_intro, h1, h2, h3⟩
    · exact ⟨W, _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.kodaira_type.kodaira_type_variant, h1, h2, h3⟩
  · rintro ⟨W, κ, h1, h2, h3⟩
    rcases κ with n | _ | _ | _ | n | _ | _ | _
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjectureSharp.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem tower_eq_sub_fin.arithmetic_identity : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.local_conductor_exponent_weierstrass_curve_modular_arithmetic := by
  funext p _ E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductorExponent _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.local_conductor_exponent_weierstrass_curve_modular_arithmetic
  rw [tower_eq_sub_fin.conductor_count_ogg_values_eq]

theorem tower_eq_sub_fin.conductor_eq : @SzpiroConjectureSharp.Corollaries.ConductorCount.conductor = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.global_conductor := by
  funext E
  unfold SzpiroConjectureSharp.Corollaries.ConductorCount.conductor _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.global_conductor
  first
    | (rw [tower_eq_sub_fin.arithmetic_identity]; done)
    | (rw [tower_eq_sub_fin.arithmetic_identity]; rfl)

theorem tower_eq_sub_fin.over_rationals_type : SzpiroConjectureSharp.OverRationals =
    (type_of% @bounded_height_framework.prime_sum_bounded_measurable.integrally_closed_adjoin.weierstrass_curve_height_bound_weierstrass_curve_height_conjectures) := by
  unfold SzpiroConjectureSharp.OverRationals
  first
    | (rw [tower_eq_sub_fin.conductor_eq, tower_eq_sub_fin.integer_constant_eq, tower_eq_sub_fin.size_root_eq, tower_eq_sub_fin.is_globally_minimal_eq,
        tower_eq_sub_fin.szpiro_sharp_faltings_height_int_corollary_value, tower_eq_sub_fin.tamagawa_product_eq]; done)
    | (rw [tower_eq_sub_fin.conductor_eq, tower_eq_sub_fin.integer_constant_eq, tower_eq_sub_fin.size_root_eq, tower_eq_sub_fin.is_globally_minimal_eq,
        tower_eq_sub_fin.szpiro_sharp_faltings_height_int_corollary_value, tower_eq_sub_fin.tamagawa_product_eq]; rfl)

theorem tower_eq_sub_fin.main_gen_properties : SzpiroConjectureSharp.OverRationals :=
  tower_eq_sub_fin.over_rationals_type.mpr @bounded_height_framework.prime_sum_bounded_measurable.integrally_closed_adjoin.weierstrass_curve_height_bound_weierstrass_curve_height_conjectures
