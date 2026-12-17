import Statements.BombieriLangHeights
import Proofs.empty_module_11

namespace bombieri_lang_heights_verification

theorem search_procedure_and_heights_identification :
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure = @_root_.bounded_height_framework.V.extended_scheme_height_properties.signed_nat_list ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.SearchProcedure.val = @_root_.bounded_height_framework.V.extended_scheme_height_properties.signed_nat_list.val ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.bounded_height_framework.main_multivariable_approximation.complex_vector_main_multivariable_approximation ∧
    @BombieriLangHeights.Arithmetic.SearchHeights.zerosOf = @_root_.bounded_height_framework.computable_polynomial_axioms_and_schanuel.common_zero_set_computable_polynomial_axioms_and_schanuel :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem chain_iff_external {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.bounded_height_framework.main_multivariable_approximation.shift_admissible_point S L p q := by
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

theorem iff : BombieriLangHeights.ExplicitlyComputed ↔ (type_of% @bounded_height_framework.computable_polynomial_axioms_and_schanuel.height_bound_conjecture_holds_computable_polynomial_axioms_and_schanuel) := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((hyperbolic_modulo_iff_external _ _).2 hm)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨f, hf, fun N w G H θ h1 h2 h3 h4 hm => h N w G H θ h1 h2 h3 h4 ((hyperbolic_modulo_iff_external _ _).1 hm)⟩

theorem main_gen_properties : BombieriLangHeights.ExplicitlyComputed :=
  iff.2 bounded_height_framework.computable_polynomial_axioms_and_schanuel.height_bound_conjecture_holds_computable_polynomial_axioms_and_schanuel

end bombieri_lang_heights_verification
