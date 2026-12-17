import Statements.BombieriLangConjecture
import Proofs.ackermann_height_bound

namespace bombieri_lang_conjecture

theorem szpiro_corollaries_definitions_match :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.bounded_height_framework.V.extended_scheme_height_properties.kaehler_differential_wedge ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.bounded_height_framework.V.extended_scheme_height_properties.tensor_exterior_power ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.bounded_height_framework.V.extended_scheme_height_properties.is_expressible_over_set ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.bounded_height_framework.V.extended_scheme_height_properties.has_transcendence_basis ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.bounded_height_framework.V.extended_scheme_height_properties.is_special_valuation_subring ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.bounded_height_framework.V.extended_scheme_height_properties.is_proportional_family ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.bounded_height_framework.V.extended_scheme_height_properties.satisfies_global_condition ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.bounded_height_framework.V.extended_scheme_height_properties.tensor_valuation_condition :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def proj_variety_to_homogeneous_prime {k : Type} [Field k] (V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.bounded_height_framework.V.extended_scheme_height_properties.projective_scheme_data k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def homogeneous_prime_to_proj_variety {k : Type} [Field k] (V : _root_.bounded_height_framework.V.extended_scheme_height_properties.projective_scheme_data k) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, homogeneous_prime_to_proj_variety (proj_variety_to_homogeneous_prime V) = V) ∧
      ∀ V : _root_.bounded_height_framework.V.extended_scheme_height_properties.projective_scheme_data k, proj_variety_to_homogeneous_prime (homogeneous_prime_to_proj_variety V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem bombieri_lang_conjecture_iff : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang ↔ _root_.bounded_height_framework.V.extended_scheme_height_properties.property_v_valuation_ring_extension :=
  ⟨fun h k _ _ V => h k (homogeneous_prime_to_proj_variety V), fun h k _ _ V => h k (proj_variety_to_homogeneous_prime V)⟩

theorem bombieri_lang_with_function_iff (G : ℕ → ℕ) : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLangWith G ↔ _root_.bounded_height_framework.V.extended_scheme_height_properties.counting_bound_zero_growth G :=
  ⟨fun h g k _ _ θ V => h g k θ (homogeneous_prime_to_proj_variety V), fun h g k _ _ θ V => h g k θ (proj_variety_to_homogeneous_prime V)⟩

theorem iff : BombieriLangConjecture.BombieriLangBound ↔
    ((type_of% @bounded_height_framework.height_bound_valuation_framework.v_space_satisfies_property) ∧ (type_of% @bounded_height_framework.height_bound_valuation_framework.ackermann_17_shifted_namespace_property)) :=
  and_congr bombieri_lang_conjecture_iff (bombieri_lang_with_function_iff _)

theorem with_forms_holds : BombieriLangConjecture.BombieriLangBound :=
  iff.2 ⟨bounded_height_framework.height_bound_valuation_framework.v_space_satisfies_property, bounded_height_framework.height_bound_valuation_framework.ackermann_17_shifted_namespace_property⟩

end bombieri_lang_conjecture
