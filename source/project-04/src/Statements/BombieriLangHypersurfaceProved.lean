import Statements.BombieriLangHypersurface
import Proofs.kaehler_differential_transfer
import Proofs.kahler_differential_transcendence

namespace vojta_hypersurface_bombieri_lang

theorem definitions_match_external_library :
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.EffectiveForm.QuotOfSize = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_rational_expression ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.bounded_height_framework.V.extended_scheme_height_properties.kaehler_differential_wedge ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.bounded_height_framework.V.extended_scheme_height_properties.tensor_exterior_power ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.bounded_height_framework.V.extended_scheme_height_properties.is_expressible_over_set ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.bounded_height_framework.V.extended_scheme_height_properties.has_transcendence_basis ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.bounded_height_framework.V.extended_scheme_height_properties.n_residue_valuation_subring ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.bounded_height_framework.V.extended_scheme_height_properties.is_proportional_family ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.bounded_height_framework.V.extended_scheme_height_properties.satisfies_global_condition ∧
    @BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.BigDivisorial = @_root_.bounded_height_framework.V.extended_scheme_height_properties.tensor_valuation_condition :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def proj_variety_to_scheme_setting {k : Type} [Field k] (V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k) : _root_.bounded_height_framework.V.extended_scheme_height_properties.projective_scheme_data k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

def proj_variety_of_homogeneous_ideal {k : Type} [Field k] (V : _root_.bounded_height_framework.V.extended_scheme_height_properties.projective_scheme_data k) : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k where
  M := V.M
  ideal := V.ideal
  isPrime := V.isPrime
  homogeneous := V.homogeneous
  relevant := V.relevant

theorem inverse {k : Type} [Field k] :
    (∀ V : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.ProjVariety k, proj_variety_of_homogeneous_ideal (proj_variety_to_scheme_setting V) = V) ∧
      ∀ V : _root_.bounded_height_framework.V.extended_scheme_height_properties.projective_scheme_data k, proj_variety_to_scheme_setting (proj_variety_of_homogeneous_ideal V) = V :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem one_hypersurface_divisorial_models_iff (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.DivisorialModels.OneHypersurface G ↔ _root_.bounded_height_framework.height_bound_valuation_framework.ideal_membership_height_bounds G :=
  ⟨fun h g k _ _ θ V => h g k θ (proj_variety_of_homogeneous_ideal V), fun h g k _ _ θ V => h g k θ (proj_variety_to_scheme_setting V)⟩

theorem general_with_iff_external (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.GeneralOver G ↔ _root_.bounded_height_framework.algebraic_independence_derivations.height_bound_property_algebraic_independence_derivations_3_3 G :=
  ⟨fun h g k _ _ θ V => h g k θ (proj_variety_of_homogeneous_ideal V), fun h g k _ _ θ V => h g k θ (proj_variety_to_scheme_setting V)⟩

theorem one_hypersurface_over_projective_heights_iff (G : ℕ → ℕ) : BombieriLangHypersurface.Arithmetic.ProjectiveHeights.OneHypersurfaceOver G ↔ _root_.bounded_height_framework.algebraic_independence_derivations.auxiliary_polynomial_existence_property G :=
  ⟨fun h g k _ _ θ V => h g k θ (proj_variety_of_homogeneous_ideal V), fun h g k _ _ θ V => h g k θ (proj_variety_to_scheme_setting V)⟩

theorem sized_data_exist_vojta_scheme_iff : BombieriLangHypersurface.Arithmetic.VojtaInequality.SchemeSetting.SizedDataExist ↔ _root_.bounded_height_framework.V.extended_scheme_height_properties.main_existence_statement_kahler_differential_scheme_theory :=
  ⟨fun h k _ _ V => h k (proj_variety_of_homogeneous_ideal V), fun h k _ _ V => h k (proj_variety_to_scheme_setting V)⟩

theorem iff : BombieriLangHypersurface.Statement ↔ ((type_of% @bounded_height_framework.height_bound_valuation_framework.ackermann_shifted_satisfies_growth_property) ∧
    ((type_of% @bounded_height_framework.algebraic_independence_derivations.ackermann_19_shifted_has_growth_property) ∧ (type_of% @bounded_height_framework.algebraic_independence_derivations.ackermann_19_shifted_has_strong_property)) ∧
      (type_of% @bounded_height_framework.V.extended_scheme_height_properties.main_existence_proof_kahler_differential_scheme_theory)) :=
  and_congr (one_hypersurface_divisorial_models_iff _) (and_congr (and_congr (general_with_iff_external _) (one_hypersurface_over_projective_heights_iff _)) sized_data_exist_vojta_scheme_iff)

theorem main_gen_properties : BombieriLangHypersurface.Statement :=
  iff.2 ⟨bounded_height_framework.height_bound_valuation_framework.ackermann_shifted_satisfies_growth_property, ⟨bounded_height_framework.algebraic_independence_derivations.ackermann_19_shifted_has_growth_property,
    bounded_height_framework.algebraic_independence_derivations.ackermann_19_shifted_has_strong_property⟩, bounded_height_framework.V.extended_scheme_height_properties.main_existence_proof_kahler_differential_scheme_theory⟩

end vojta_hypersurface_bombieri_lang
