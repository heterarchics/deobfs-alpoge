module
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Polynomial

variable {g M : ℕ}

private lemma integral_elem_in_valuation_subring_ext {R K : Type} [CommRing R] [Field K] (f : R →+* K)
    (O : ValuationSubring K) (hO : ∀ a, f a ∈ O) {x : K} (hx : f.IsIntegralElem x) : x ∈ O := by
  obtain ⟨p, hp, hpx⟩ := hx
  let φ : R →+* O := f.codRestrict O.toSubring hO
  have hφ : (algebraMap O K).comp φ = f := by ext; rfl
  have hint : IsIntegral O x := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [eval₂_map, hφ, hpx]
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

private lemma valuation_bound_from_ratios {L F : Type} [Field L] [NumberField L] [Field F] [Algebra L F]
    (hM : 0 < M) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (b : derivation_rank_kernel_structure g M)
    (O : ValuationSubring (intermediate_field_from_ratio hM ρ))
    (hO : ∀ a : 𝓞 L, algebraMap L (intermediate_field_from_ratio hM ρ) a ∈ O)
    (hb : ∀ c, normalized_evaluation hM ρ c / normalized_evaluation hM ρ b ∈ O) :
    integral_closure_with_ratios hM ρ b ≤ O.toSubring := by
  rw [integral_closure_with_ratios, Subring.closure_le]
  rintro x (hx | ⟨c, rfl⟩)
  · exact integral_elem_in_valuation_subring_ext _ O hO hx
  · exact hb c

theorem uniform_height_bound_from_implication_chain : main_implication_chain_gaussian_theta_transformations_3 := by
  intro hcover h_deformation g
  obtain ⟨M₀, h_continuous_bound, h⟩ := h_deformation g
  refine ⟨M₀, h_continuous_bound, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨c, hc, hcs⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm
  let e := Fintype.equivFin (derivation_rank_kernel_structure g M)
  refine ⟨c, Fintype.card (derivation_rank_kernel_structure g M), fun k => integral_closure_with_ratios hM ρ (e.symm k), hc,
    fun O hO => ?_, fun k => hcs _⟩
  obtain ⟨b, hb⟩ := hcover g M hM τ hτ L i F ρ hρ O
  refine ⟨e b, ?_⟩
  simpa only [Equiv.symm_apply_apply] using valuation_bound_from_ratios hM ρ b O hO hb

end bounded_height_framework_2.gaussian_theta_transformations
