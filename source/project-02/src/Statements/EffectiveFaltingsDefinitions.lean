import Statements.EffectiveFaltings
import Proofs.cone_law_height_bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace effective_faltings_root_correspondence

theorem definitions_equivalence_bundle :
    @EffectiveFaltings.AbelianSetting.Algebraic = @_root_.abelian_variety_computability.hypothesis_bundle_discriminant_height_main ∧
    @EffectiveFaltings.AbelianSetting.Ground = @_root_.abelian_variety_computability.setup_hypotheses_bundle ∧
    @EffectiveFaltings.AbelianSetting.specMap = @_root_.abelian_variety_computability.spec_map_of_ring_hom_abelian_variety_computability ∧
    @EffectiveFaltings.AbelianSetting.value = @_root_.abelian_variety_computability.gen_element_of_index_schanuel_main_existence ∧
    @EffectiveFaltings.Corollaries.LogCotangent.Homogeneous = @_root_.valuation_height_bounds_3.derivation_height_main.abelian_function_data ∧
    @EffectiveFaltings.Corollaries.LogCotangent.coeffHeight = @_root_.valuation_height_bounds_3.derivation_height_main.polynomial_log_height :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev abelian_variety_to_root_abelian_variety {K : Type} [Field K] (A : EffectiveFaltings.AbelianSetting.AbelianVariety K) :
    _root_.abelian_variety_computability.proper_integral_group_scheme K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev charts_to_root_charts {K : EffectiveFaltings.AbelianSetting.Ground} {A : EffectiveFaltings.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.abelian_variety_computability.proper_integral_group_scheme.chart_data_matrix_quadratic_forms (K := K) (abelian_variety_to_root_abelian_variety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev root_abelian_variety_to_effective_faltings {K : Type} [Field K] (A : _root_.abelian_variety_computability.proper_integral_group_scheme K) :
    EffectiveFaltings.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev root_charts_to_effective_faltings_charts {K : _root_.abelian_variety_computability.setup_hypotheses_bundle} {A : _root_.abelian_variety_computability.proper_integral_group_scheme K} {m : ℕ}
    (c : A.chart_data_matrix_quadratic_forms m) : EffectiveFaltings.AbelianSetting.AbelianVariety.Charts (K := K) (root_abelian_variety_to_effective_faltings A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.chosen_section_at_j_is_one, c.inf_eq, c.ratio_mul, c.generate⟩

theorem off_cosets_with_iff_root (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltings.AbelianSetting.OffCosetsWith a B ↔ _root_.abelian_variety_computability.height_bound_statement_abelian_variety_computability a B := by
  constructor
  · intro h g K choice_I2_lower_bound A r c
    exact @h g K choice_I2_lower_bound (root_abelian_variety_to_effective_faltings A) r (root_charts_to_effective_faltings_charts c)
  · intro h g K choice_I2_lower_bound A r c
    exact @h g K choice_I2_lower_bound (abelian_variety_to_root_abelian_variety A) r (charts_to_root_charts c)

theorem f_is_additive : EffectiveFaltings.AbelianSetting.AdditionLawsExist ↔ _root_.abelian_variety_computability.cone_existence_property_abelian_variety_computability := by
  constructor
  · intro h K choice_I2_lower_bound A r c
    exact @h K choice_I2_lower_bound (root_abelian_variety_to_effective_faltings A) r (root_charts_to_effective_faltings_charts c)
  · intro h K choice_I2_lower_bound A r c
    exact @h K choice_I2_lower_bound (abelian_variety_to_root_abelian_variety A) r (charts_to_root_charts c)

end effective_faltings_root_correspondence

end
