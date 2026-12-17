import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



open CategoryTheory AlgebraicGeometry geometric_setup_field_extension_valuation in
theorem valuation_bounded_on_span (hS : affine_open_valuation_axioms) (hR : iterative_approximation_estimates) {Φ : geometric_setup_field_extension_valuation} {E : Type} [Field E]
    (φ : Φ.pullback_context E) (P : Φ.affine_cover_pair) (L : Type) [Field L] [Algebra E L] (t : P.A →+* E)
    (ρ : P.B →+* L) (ht : ∀ g, stalk_value_at_closed_point φ.t (V := P.V) g (t g))
    (hρ : ρ.comp (algebraMap P.A P.B) = (algebraMap E L).comp t) : derivative_region φ.q ∈ P.U := by
  obtain ⟨p, hp, -⟩ := (hS Φ.X P.U L).2 P.affine ρ
  obtain ⟨hpU, -⟩ := hp 1
  have h1 : ∀ g : P.A, stalk_value_at_closed_point (p ≫ Φ.π) (V := P.V) g ((algebraMap E L).comp t g) := by
    intro g
    rw [← hρ]
    exact (((hS Φ.X P.U L).1 p).2.2 Φ.T Φ.π P.V P.le g _ hpU).1 (hp _)
  have h2 : ∀ g : P.A,
      stalk_value_at_closed_point (spec (algebraMap E L) ≫ φ.t) (V := P.V) g ((algebraMap E L).comp t g) :=
    fun g => ((hS Φ.T P.V E).1 φ.t).2.1 L (algebraMap E L) g _ (ht g)
  have heq : p ≫ Φ.π = spec (algebraMap E L) ≫ φ.t :=
    ((hS Φ.T P.V L).2 P.is_affine_open_3 ((algebraMap E L).comp t)).unique h1 h2
  have hq : derivative_region (φ.isPullback.lift p _ heq ≫ φ.i) ∈ P.U := by
    rw [φ.isPullback.lift_fst]
    exact hpU
  have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U :=
    (genericPoint_specializes (derivative_region (φ.isPullback.lift p _ heq))).mem_open
      (φ.i ⁻¹ᵁ P.U).isOpen hq
  show derivative_region (generic_point_to_integral_scheme φ.C.X ≫ φ.i) ∈ P.U
  rw [(hR φ.C.X Φ.X φ.i).1]
  exact hg

theorem implication_chain_7_holds : implication_chain_six_hypotheses_transcendental := by
  intro _ hS hR hA hF Φ E _ _ φ P L _ _ t ρ ht hgen pred_trace
  have hU := valuation_bounded_on_span hS hR φ P L t ρ ht hgen.1
  obtain ⟨t₀, ρ₀, hr⟩ := (hF Φ E φ P).1 hU
  obtain ⟨-, normalized_ratio_eq_p, cone_witt_cond, huniv⟩ := (hF Φ E φ P).2 t₀ ρ₀ hr
  obtain ⟨hV, -⟩ := ht 0
  obtain ⟨ψ, hψ⟩ := ((hS Φ.T P.V E).1 φ.t).1 hV
  have h_norm_sq_nonneg : t₀ = t := RingHom.ext fun g =>
    (((hψ g).1 _).1 (hr.2.1 g)).symm.trans (((hψ g).1 _).1 (ht g))
  subst h_norm_sq_nonneg
  obtain ⟨μ, hμ⟩ := huniv L ρ hgen.1
  have h_coeff_bounded_2 := hA E φ.C _ _ normalized_ratio_eq_p cone_witt_cond
  have := h_coeff_bounded_2.is_dedekind_domain_2
  have := h_coeff_bounded_2.finiteType
  have := h_coeff_bounded_2.fraction
  have existence_of_differentiable_determinant_function : RingHom.ker μ = ⊥ := by
    by_contra kernel_nonzero
    have : (RingHom.ker μ).IsMaximal := (RingHom.ker_isPrime μ).isMaximal kernel_nonzero
    let := Ideal.Quotient.field (RingHom.ker μ)
    have : Algebra.FiniteType E (_ ⧸ RingHom.ker μ) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E _)
        (Ideal.Quotient.mkₐ_surjective E _)
    have := finite_of_finite_type_of_isJacobsonRing E (_ ⧸ RingHom.ker μ)
    have : Algebra.IsIntegral E (_ ⧸ RingHom.ker μ) := Algebra.IsIntegral.of_finite E _
    have hint : ∀ x, IsIntegral E (μ x) := fun x => by
      rw [← Ideal.kerLiftAlg_mk]
      exact (Algebra.IsIntegral.isIntegral _).map _
    have htop : algebraicClosure E L = ⊤ := by
      rw [eq_top_iff, ← hgen.2, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      rw [← hμ a]
      exact hint _
    exact (Algebra.transcendental_iff_not_isAlgebraic.1 pred_trace)
      ((algebraicClosure.eq_top_iff E L).1 htop)
  have hinj : Function.Injective μ := (injective_iff_map_eq_zero μ).2 fun x hx => by
    have hx' : x ∈ RingHom.ker μ := hx
    rw [existence_of_differentiable_determinant_function] at hx'
    exact hx'
  let f : φ.C.field →ₐ[E] L := IsFractionRing.liftAlgHom (K := φ.C.field) hinj
  have hsurj : Function.Surjective f := by
    have htop : f.fieldRange = ⊤ := by
      rw [eq_top_iff, ← hgen.2, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      rw [← hμ a]
      exact ⟨_, IsFractionRing.lift_algebraMap hinj _⟩
    intro y
    have hy : y ∈ f.fieldRange := htop ▸ IntermediateField.mem_top
    exact hy
  exact ⟨AlgEquiv.ofBijective f ⟨f.toRingHom.injective, hsurj⟩⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
