import Proofs.derivation_frame_lift
import Proofs.monomial_valuation_span
noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open Module NumberField KaehlerDifferential smooth_proper_integral_curve
open Scheme (is_wth_power_form)
open scoped ENNReal NNReal
namespace main_result_241
theorem finrank_eq_span_dim {E K V : Type} [Field E] [Field K] [Algebra E K] [AddCommGroup V] [Module K V] [Module E V]
    [IsScalarTower E K V] {ω : V} (hω : Function.Bijective fun φ : K => φ • ω) {S : Submodule E V} {n : ℕ}
    {s : Fin n → K} (hs : LinearIndependent E s) (h : ∀ φ : K, φ • ω ∈ S ↔ φ ∈ Submodule.span E (.range s)) :
    finrank E S = n := by
  let Φ : K ≃ₗ[E] V := .ofBijective ((LinearMap.toSpanSingleton K V ω).restrictScalars E) hω
  have e : S = (Submodule.span E (.range s)).map (Φ : K →ₗ[E] V) := by
    rw [← Submodule.map_comap_eq_of_surjective (f := (Φ : K →ₗ[E] V)) Φ.surjective S]
    exact congrArg _ (Submodule.ext h)
  rw [e, Φ.finrank_map_eq, finrank_span_eq_card hs, Fintype.card_fin]
end main_result_241
open main_result_241
theorem main_result_241 : hypothesis_implies_rank_formula_result := by
  intro k E _ _ C hg
  have hK := (k.feasible_set_def E C).1
  obtain ⟨t, ht, hfd⟩ := hK.1
  obtain ⟨d, d1, -, hp, hf, -⟩ := Scheme.differential_form_properties k.toscheme_data_bundle E C t ht
  obtain ⟨hex, hb⟩ := derivation_frame_lift.bounded_commutator_decomposition k hK d1
  obtain ⟨g, s, hs⟩ := hex 1
  obtain rfl : C.genus_2 = g := finrank_eq_span_dim ((k.separating_polynomial_def E C.field hK.1).2.2 t ⟨ht, inferInstance⟩) hs.1
    fun φ => (hf φ).trans (hs.2 φ)
  refine ⟨finrank_eq_span_dim (trivial_eq.bijective_scalar_multiplication C k ht 1) hs.1 fun φ => (hp 1 φ).trans (hs.2 φ), fun m hm => ?_⟩
  obtain ⟨e, he⟩ := hb _ s hs hg m hm
  exact finrank_eq_span_dim (trivial_eq.bijective_scalar_multiplication C k ht m) he.1 fun φ => (hp m φ).trans (he.2 φ)
end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
