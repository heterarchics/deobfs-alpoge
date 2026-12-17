import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace spec_evaluation_map_properties
open CategoryTheory AlgebraicGeometry

def evaluation_2 (sl_condition : affine_open_valuation_axioms) (Φ : geometric_setup_field_extension_valuation) (P : Φ.affine_cover_pair) {K : Type} [Field K]
    (φ : P.A →+* K) :
    Spec (.of K) ⟶ Φ.T :=
  ((sl_condition Φ.T P.V K).2 P.is_affine_open_3 φ).exists.choose

theorem spec_iso_factorization (sl_condition : affine_open_valuation_axioms) (Φ : geometric_setup_field_extension_valuation) (P : Φ.affine_cover_pair) {K : Type} [Field K]
    (φ : P.A →+* K) (a : P.A) : stalk_value_at_closed_point (evaluation_2 sl_condition Φ P φ) (V := P.V) a (φ a) :=
  ((sl_condition Φ.T P.V K).2 P.is_affine_open_3 φ).exists.choose_spec a

theorem evaluation_map_injective_spec_evaluation_map_properties (sl_condition : affine_open_valuation_axioms) (Φ : geometric_setup_field_extension_valuation) (P : Φ.affine_cover_pair) (K : Type) [Field K] :
    Function.Injective (evaluation_2 sl_condition Φ P (K := K)) := by
  intro φ ψ h
  have h1 := spec_iso_factorization sl_condition Φ P φ
  have h2 := spec_iso_factorization sl_condition Φ P ψ
  rw [h] at h1
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((sl_condition Φ.T P.V K).1 (evaluation_2 sl_condition Φ P ψ)).1 hV
  ext a
  exact (((hχ a).1 _).1 (h1 a)).symm.trans (((hχ a).1 _).1 (h2 a))

theorem values_in_subring (sl_condition : affine_open_valuation_axioms) (Φ : geometric_setup_field_extension_valuation) (P : Φ.affine_cover_pair) {K : Type} [Field K]
    (φ : P.A →+* K) (g : P.A) (hg : φ g ≠ 0) :
    derivative_region (evaluation_2 sl_condition Φ P φ) ∈ Φ.T.basicOpen (U := P.V) g := by
  have h1 := spec_iso_factorization sl_condition Φ P φ
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((sl_condition Φ.T P.V K).1 (evaluation_2 sl_condition Φ P φ)).1 hV
  rw [← (hχ g).2, ((hχ g).1 _).1 (h1 g)]
  exact hg

end spec_evaluation_map_properties

theorem prop_implication_chain_8_holds : implication_chain_five_hypotheses_specialization := by
  intro G sl_condition h_analytic_6 h_le_hi Φ P g hMod local_smoothness_2 K L _ _ _ _ h_symplectic_invariance
  have fib : ∀ φ ∈ {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, is_denominator t ρ},
      ∃ F : Φ.pullback_context K, F.t = spec_evaluation_map_properties.evaluation_2 sl_condition Φ P φ ∧
        Nonempty (F.C.field ≃ₐ[K] L) := by
    rintro φ ⟨hg, ρ, hρ⟩
    obtain ⟨F, hF⟩ := h_analytic_6 Φ K _ (local_smoothness_2 _ (spec_evaluation_map_properties.values_in_subring sl_condition Φ P φ g hg))
    refine ⟨F, hF, h_le_hi Φ K F P L φ ρ ?_ hρ h_symplectic_invariance⟩
    intro a
    rw [hF]
    exact spec_evaluation_map_properties.spec_iso_factorization sl_condition Φ P φ a
  rcases Set.eq_empty_or_nonempty
      {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, is_denominator t ρ} with h | ⟨φ₀, h₀⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨F₀, -, ⟨e₀⟩⟩ := fib φ₀ h₀
  refine (Set.Finite.preimage (spec_evaluation_map_properties.evaluation_map_injective_spec_evaluation_map_properties sl_condition Φ P K).injOn
    (hMod K F₀.C)).subset ?_
  intro φ hφ
  obtain ⟨F, hF, ⟨e⟩⟩ := fib φ hφ
  obtain ⟨i, hi⟩ := (G.hahn_series_valuation K F.C F₀.C).2 ⟨e.trans e₀.symm⟩
  refine ⟨CategoryTheory.CategoryStruct.comp i.inv F.i, ?_⟩
  show CategoryTheory.IsPullback _ _ _ (spec_evaluation_map_properties.evaluation_2 sl_condition Φ P φ)
  rw [← hF]
  exact F.isPullback.of_iso i (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
    (CategoryTheory.Iso.refl _) (by simp) (by simp [hi]) (by simp) (by simp)

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
