import Statements.BombieriLangConjecture
import Proofs.birational_geometry_cone_bound

namespace lang_vojta_finiteness

theorem hypersurfaces_identification :
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.bounded_height_framework_2.V.extended_scheme_height_properties.kaehler_differential_wedge ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.bounded_height_framework_2.V.extended_scheme_height_properties.tensor_exterior_power ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.bounded_height_framework_2.V.extended_scheme_height_properties.has_transcendence_basis ∧
    @BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.bounded_height_framework_2.V.extended_scheme_height_properties.is_proportional_family ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.bounded_evaluation_condition_cone_bound_implication_chain ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.tensor_decomposition_cone_bound_implication_chain ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.good_decomposition_property ∧
    @BombieriLangConjecture.Arithmetic.Hyperbolic.HyperbolicFinite = @_root_.bounded_height_framework_2.main_multivariable_approximation.finiteness_of_projective_variety :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def model_to_generating_tuple {k K : Type} [Field k] [Field K] [Algebra k K] (Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K) :
    _root_.bounded_height_framework_2.V.extended_scheme_height_properties.cone_data_transcendence_cone_existence k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_eq_top_2 := Y.adjoin_x

def generating_tuple_to_model {k K : Type} [Field k] [Field K] [Algebra k K] (Y : _root_.bounded_height_framework_2.V.extended_scheme_height_properties.cone_data_transcendence_cone_existence k K) :
    BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K where
  M := Y.M
  x := Y.x
  x_zero := Y.x_zero
  x_ne := Y.x_ne
  adjoin_x := Y.adjoin_eq_top_2

theorem inverse {k K : Type} [Field k] [Field K] [Algebra k K] :
    (∀ Y : BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.Model k K, generating_tuple_to_model (model_to_generating_tuple Y) = Y) ∧
      ∀ Y : _root_.bounded_height_framework_2.V.extended_scheme_height_properties.cone_data_transcendence_cone_existence k K, model_to_generating_tuple (generating_tuple_to_model Y) = Y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem lang_vojta_generated_iff_finite_exceptional_set : BombieriLangConjecture.Arithmetic.Hyperbolic.Log.LangVojtaGenerated ↔ _root_.bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.finite_exceptional_set_from_witness_cone_bound_implication_chain_3 :=
  ⟨fun h k K _ _ _ _ Y => h k K (generating_tuple_to_model Y), fun h k K _ _ _ _ Y => h k K (model_to_generating_tuple Y)⟩

theorem iff : BombieriLangConjecture.LangVojtaFiniteness ↔
    ((type_of% @bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.finite_exceptional_set_from_witness_cone_bound_implication_chain_2) ∧ (type_of% @bounded_height_framework_2.main_multivariable_approximation.finiteness_of_projective_variety_over_number_field)) :=
  and_congr lang_vojta_generated_iff_finite_exceptional_set Iff.rfl

theorem varieties_proved : BombieriLangConjecture.LangVojtaFiniteness :=
  iff.2 ⟨bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.finite_exceptional_set_from_witness_cone_bound_implication_chain_2, bounded_height_framework_2.main_multivariable_approximation.finiteness_of_projective_variety_over_number_field⟩

end lang_vojta_finiteness
