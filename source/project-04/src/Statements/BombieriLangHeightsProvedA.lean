import Statements.BombieriLangHeights
import Proofs.schanuel_nullstellensatz
import Proofs.transcendence_schanuel

namespace bombieri_lang_bridge

theorem definitions_match_external_library :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.bounded_height_framework.V.algebraic_independence_bounding.main_estimates_and_descent ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_algebraic_dependence ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.bounded_height_framework.V.algebraic_independence_bounding.val_in_adjoin ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.bounded_height_framework.V.extended_scheme_height_properties.kaehler_differential_wedge ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.bounded_height_framework.V.extended_scheme_height_properties.tensor_exterior_power ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.bounded_height_framework.V.extended_scheme_height_properties.is_expressible_over_set ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.bounded_height_framework.V.extended_scheme_height_properties.has_transcendence_basis ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.bounded_height_framework.V.extended_scheme_height_properties.n_residue_valuation_subring ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.bounded_height_framework.V.extended_scheme_height_properties.is_proportional_family ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.bounded_height_framework.V.extended_scheme_height_properties.satisfies_global_condition ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.count = @_root_.bounded_height_framework.transcendence_height_bounds.fiber_card ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.Data = @_root_.bounded_height_framework.transcendence_height_bounds.bounded_degree_polynomial_system ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.bounded_height_framework.main_multivariable_approximation.complex_vector_main_multivariable_approximation ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.NoEntireCurve = @_root_.bounded_height_framework.main_multivariable_approximation.commutative_image_property ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.bounded_evaluation_condition_cone_bound_implication_chain ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.tensor_decomposition_cone_bound_implication_chain ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.good_decomposition_property ∧
    @BombieriLangHeights.Arithmetic.Brody.value = @_root_.bounded_height_framework.transcendence_height_bounds_2.extend_eval_to_K ∧
    @BombieriLangHeights.Arithmetic.Brody.IsForm = @_root_.bounded_height_framework.transcendence_height_bounds_2.separated_uniform_bound ∧
    @BombieriLangHeights.Arithmetic.Brody.cone = @_root_.bounded_height_framework.transcendence_height_bounds_2.span_set ∧
    @BombieriLangHeights.Arithmetic.Brody.boundary = @_root_.bounded_height_framework.transcendence_height_bounds_2.boundary_data ∧
    @BombieriLangHeights.Arithmetic.ProjectiveHeights.zerosAt = @_root_.bounded_height_framework.algebraic_independence_derivations.nonvanishing_solution_set_algebraic_independence_derivations_3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def site_to_external_data {M : ℕ} (X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M) : _root_.bounded_height_framework.transcendence_height_bounds.transcendence_data_transcendence_height_bounds_2 M :=
  @_root_.bounded_height_framework.transcendence_height_bounds.transcendence_data_transcendence_height_bounds_2.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

def external_data_to_site {M : ℕ} (X : _root_.bounded_height_framework.transcendence_height_bounds.transcendence_data_transcendence_height_bounds_2 M) : BombieriLangHeights.Arithmetic.HeightTransfer.Site M :=
  @BombieriLangHeights.Arithmetic.HeightTransfer.Site.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

theorem inverse {M : ℕ} : (∀ X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M, external_data_to_site (site_to_external_data X) = X) ∧
    ∀ X : _root_.bounded_height_framework.transcendence_height_bounds.transcendence_data_transcendence_height_bounds_2 M, site_to_external_data (external_data_to_site X) = X :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem chain_iff_external {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.bounded_height_framework.main_multivariable_approximation.chain_of_boxes S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

theorem hyperbolic_modulo_iff_external {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ _root_.bounded_height_framework.main_multivariable_approximation.separated_set_condition S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chain_iff_external S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chain_iff_external S L p q).1 hL.2⟩⟩

theorem level_with_iff_external (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.LevelWith G ↔ _root_.bounded_height_framework.algebraic_independence_derivations.height_bound_with_polynomials_algebraic_independence_derivations_3 G :=
  ⟨fun h g M r m B e X => h g M r m B e (external_data_to_site X),
    fun h g M r m B e X => h g M r m B e (site_to_external_data X)⟩

theorem general_with_iff_external (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.GeneralWith G ↔ _root_.bounded_height_framework.algebraic_independence_derivations.height_bound_simple G :=
  ⟨fun h g M X => h g M (external_data_to_site X),
    fun h g M X => h g M (site_to_external_data X)⟩

theorem projective_special_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.SpecialWith G ↔ _root_.bounded_height_framework.algebraic_independence_derivations.auxiliary_dichotomy_with_ackermann G :=
  ⟨fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨site_to_external_data X, hX⟩,
    fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨external_data_to_site X, hX⟩⟩

theorem projective_hyperbolic_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.HyperbolicWith G ↔ _root_.bounded_height_framework.algebraic_independence_derivations.auxiliary_height_bound_extended G :=
  ⟨fun h g M E hM hE F _ _ σ θ hθ y hy neg_low_s => h g M E hM hE F σ θ hθ y hy (neg_low_s.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (hyperbolic_modulo_iff_external _ _).2 h3⟩),
    fun h g M E hM hE F _ _ σ θ hθ y hy neg_low_s => h g M E hM hE F σ θ hθ y hy (neg_low_s.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (hyperbolic_modulo_iff_external _ _).1 h3⟩)⟩

theorem logarithmic_general_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.GeneralWith G ↔ _root_.bounded_height_framework.transcendence_schanuel.height_bound_simple G :=
  ⟨fun h g M r e B X => h g M r e B (external_data_to_site X),
    fun h g M r e B X => h g M r e B (site_to_external_data X)⟩

theorem logarithmic_special_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.SpecialWith G ↔ _root_.bounded_height_framework.transcendence_schanuel.auxiliary_dichotomy_with_ackermann G :=
  ⟨fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨site_to_external_data X, hX⟩,
    fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨external_data_to_site X, hX⟩⟩

theorem logarithmic_hyperbolic_iff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.HyperbolicWith G ↔ _root_.bounded_height_framework.transcendence_schanuel.auxiliary_height_bound_extended G :=
  ⟨fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((hyperbolic_modulo_iff_external _ _).2 hm),
    fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((hyperbolic_modulo_iff_external _ _).1 hm)⟩

theorem iff : BombieriLangHeights.FromEquations ↔
    ((type_of% @bounded_height_framework.algebraic_independence_derivations.step_three) ∧
      (type_of% @bounded_height_framework.algebraic_independence_derivations.schanuel_condition_holds_transcendence_schanuel) ∧
      (type_of% @bounded_height_framework.algebraic_independence_derivations.shift_variable_hom) ∧
      (type_of% @bounded_height_framework.algebraic_independence_derivations.effective_nullstellensatz_conjecture_holds_transcendence_schanuel) ∧
      (type_of% @bounded_height_framework.transcendence_schanuel.schanuel_condition_holds_transcendence_schanuel) ∧
      (type_of% @bounded_height_framework.transcendence_schanuel.shift_variable_hom) ∧
      (type_of% @bounded_height_framework.transcendence_schanuel.effective_nullstellensatz_conjecture_holds_transcendence_schanuel)) :=
  and_congr (level_with_iff_external _) (and_congr (general_with_iff_external _) (and_congr (projective_special_iff _) (and_congr (projective_hyperbolic_iff _)
    (and_congr (logarithmic_general_iff _) (and_congr (logarithmic_special_iff _) (logarithmic_hyperbolic_iff _))))))

theorem main_gen_properties : BombieriLangHeights.FromEquations :=
  iff.2 ⟨bounded_height_framework.algebraic_independence_derivations.step_three, bounded_height_framework.algebraic_independence_derivations.schanuel_condition_holds_transcendence_schanuel, bounded_height_framework.algebraic_independence_derivations.shift_variable_hom, bounded_height_framework.algebraic_independence_derivations.effective_nullstellensatz_conjecture_holds_transcendence_schanuel, bounded_height_framework.transcendence_schanuel.schanuel_condition_holds_transcendence_schanuel, bounded_height_framework.transcendence_schanuel.shift_variable_hom, bounded_height_framework.transcendence_schanuel.effective_nullstellensatz_conjecture_holds_transcendence_schanuel⟩

end bombieri_lang_bridge
