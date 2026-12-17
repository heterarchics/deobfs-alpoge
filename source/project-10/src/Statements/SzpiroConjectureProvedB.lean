import Statements.SzpiroConjecture
import Proofs.weierstrass_curve_height

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem tower_eq_ref.szpiro_abc_tower_equals_reference : @SzpiroConjecture.AbcStatement.tower = @_root_.diophantine_approximation_height_bounds.sub_fin_succ := rfl

theorem tower_eq_ref.szpiro_conductor_count_properties :
    @SzpiroConjecture.Corollaries.ConductorCount.HasCoefficientOrders = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.divisibility_conditions ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasCuspAtOrigin = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.p_divides_a3_a4_a6_b2 ∧
    @SzpiroConjecture.Corollaries.ConductorCount.cubicDisc = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.weierstrass_discriminant_expr ∧
    @SzpiroConjecture.Corollaries.ConductorCount.HasStarOrders = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.type_n_condition ∧
    @SzpiroConjecture.Corollaries.ConductorCount.SatisfiesStarCondition = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.nondivisibility_condition_n ∧
    @SzpiroConjecture.Corollaries.ConductorCount.IsModelOf = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.isomorphic_over_q_p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tower_eq_ref.is_globally_minimal_eq : @SzpiroConjecture.Corollaries.IsGloballyMinimal = @_root_.valuation_height_bounds_4.minimal_discriminant := rfl

theorem tower_eq_ref.size_root_eq : @SzpiroConjecture.Corollaries.sizeRoot = @_root_.valuation_height_bounds_4.height_bound_expression_valuation_height_bounds_5 := rfl

theorem tower_eq_ref.integer_constant_eq : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant = @_root_.bounded_height_framework.growth_bound_monotonicity.helper_fn_n := by
  funext n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.integerConstant _root_.bounded_height_framework.growth_bound_monotonicity.helper_fn_n
  rw [tower_eq_ref.szpiro_abc_tower_equals_reference]

theorem tower_eq_ref.conductor_count_ogg_values_eq : @SzpiroConjecture.Corollaries.ConductorCount.oggValues = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.conductor_candidate_set := by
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
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeI n, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIII, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIV, h1, h2, h3⟩
    · cases n with
      | zero => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar 0, h1, h2, h3⟩
      | succ n => exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIStar (n + 1), h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIVStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIIStar, h1, h2, h3⟩
    · exact ⟨W, SzpiroConjecture.Corollaries.ConductorCount.KodairaSymbol.typeIIStar, h1, h2, h3⟩

theorem tower_eq_ref.arithmetic_identity : @SzpiroConjecture.Corollaries.ConductorCount.conductorExponent = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.local_conductor_exponent_weierstrass_curve_modular_arithmetic := by
  funext p _ E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductorExponent _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.local_conductor_exponent_weierstrass_curve_modular_arithmetic
  rw [tower_eq_ref.conductor_count_ogg_values_eq]

theorem tower_eq_ref.conductor_eq : @SzpiroConjecture.Corollaries.ConductorCount.conductor = @_root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.global_conductor := by
  funext E
  unfold SzpiroConjecture.Corollaries.ConductorCount.conductor _root_.valuation_height_bounds_4.weierstrass_curve_modular_arithmetic.global_conductor
  first
    | (rw [tower_eq_ref.arithmetic_identity]; done)
    | (rw [tower_eq_ref.arithmetic_identity]; rfl)

theorem tower_eq_ref.over_rationals_type : SzpiroConjecture.OverRationals =
    (type_of% fun n W hΔ hW B hB => (@bounded_height_framework.prime_sum_bounded_measurable.integrally_closed_adjoin.weierstrass_curve_height_bound_weierstrass_curve_height_conjectures n W hΔ hW B hB).1) := by
  unfold SzpiroConjecture.OverRationals
  first
    | (rw [tower_eq_ref.conductor_eq, tower_eq_ref.integer_constant_eq, tower_eq_ref.size_root_eq, tower_eq_ref.is_globally_minimal_eq]; done)
    | (rw [tower_eq_ref.conductor_eq, tower_eq_ref.integer_constant_eq, tower_eq_ref.size_root_eq, tower_eq_ref.is_globally_minimal_eq]; rfl)

theorem tower_eq_ref.main_gen_properties : SzpiroConjecture.OverRationals :=
  tower_eq_ref.over_rationals_type.mpr fun n W hΔ hW B hB => (@bounded_height_framework.prime_sum_bounded_measurable.integrally_closed_adjoin.weierstrass_curve_height_bound_weierstrass_curve_height_conjectures n W hΔ hW B hB).1
