import Statements.BombieriLangHeights
import Proofs.ackermann_height_bound

namespace vojta_inequality_type_equivalences

theorem szpiro_corollaries_definitions_match :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.bounded_height_framework.V.algebraic_independence_bounding.structure_equivalence_under_substitution ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.bounded_height_framework.V.extended_scheme_height_properties.is_special_valuation_subring :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def toPair (P : BombieriLangHeights.AbcStatement.Pair) : _root_.diophantine_approximation_height_bounds.Pair :=
  @_root_.diophantine_approximation_height_bounds.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.adjoin_x P.n P.der P.r P.g P.deg P.homogeneous P.proper

def reference_pair_to_abc_pair (P : _root_.diophantine_approximation_height_bounds.Pair) : BombieriLangHeights.AbcStatement.Pair :=
  @BombieriLangHeights.AbcStatement.Pair.mk P.K P.field P.charZero P.M P.x P.x_zero P.x_ne P.adjoin_eq_top_4 P.n P.shift_deriv P.r P.g P.deg P.homogeneous P.proper

theorem inverse : (∀ P, reference_pair_to_abc_pair (toPair P) = P) ∧ ∀ P, toPair (reference_pair_to_abc_pair P) = P :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem bombieri_lang_with_function_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.DivisorialModels.LangVojtaWith G ↔ _root_.bounded_height_framework.height_bound_valuation_framework.counting_bound_product_form G :=
  ⟨fun h g P => h g (reference_pair_to_abc_pair P), fun h g P => h g (toPair P)⟩

theorem log_forms_divisorial_equivalence : BombieriLangHeights.LogFormsAreDivisorial ↔ (type_of% @bounded_height_framework.height_bound_valuation_framework.pair_property_implies_good) :=
  ⟨fun h {P m k f} => h (reference_pair_to_abc_pair P) m k f, fun h P m k f => @h (toPair P) m k f⟩

theorem iff : BombieriLangHeights.WithForms ↔ ((type_of% @bounded_height_framework.height_bound_valuation_framework.ackermann_17_shifted_uniqueness) ∧
    (type_of% @bounded_height_framework.height_bound_valuation_framework.pair_property_implies_good)) :=
  and_congr (bombieri_lang_with_function_iff _) log_forms_divisorial_equivalence

theorem with_forms_holds : BombieriLangHeights.WithForms :=
  iff.2 ⟨bounded_height_framework.height_bound_valuation_framework.ackermann_17_shifted_uniqueness, @bounded_height_framework.height_bound_valuation_framework.pair_property_implies_good⟩

end vojta_inequality_type_equivalences
