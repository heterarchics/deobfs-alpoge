module
public import Proofs.valuation_ring_smooth_frame

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_formally_etale_criteria

open NumberField IsDedekindDomain

private theorem kaehler_differential_span_transfer {R A S : Type} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S] [Subsingleton Ω[A⁄R]]
    {ι : Type} (t : ι → S)
    (h : Submodule.span S (Set.range fun i => KaehlerDifferential.D A S (t i)) = ⊤) :
    Submodule.span S (Set.range fun i => KaehlerDifferential.D R S (t i)) = ⊤ := by
  let f := KaehlerDifferential.map R A S S
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, ← KaehlerDifferential.range_mapBaseChange, LinearMap.range_eq_bot]
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  rw [eq_top_iff]
  intro ω _
  have hω : f ω ∈ Submodule.map f
      (Submodule.span S (Set.range fun i => KaehlerDifferential.D R S (t i))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    have e : (⇑f ∘ fun i => KaehlerDifferential.D R S (t i)) = fun i => KaehlerDifferential.D A S (t i) :=
      funext fun i => by simp [f, KaehlerDifferential.map_D]
    rw [e, h]
    exact Submodule.mem_top
  obtain ⟨ω', h_omega_ge_half, e⟩ := hω
  rwa [hinj e] at h_omega_ge_half

public theorem smooth_adjoint_condition_holds : smooth_adjoint_condition := by
  intro L K _ _ _ _ g w O T hind height_one_integral_cond complex_sign_to_zmod2 S hS
  let F := IntermediateField.adjoin L (Set.range T)
  let T' : Fin g → F := fun i => ⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have h_alg_indep_8 : AlgebraicIndependent L T' := AlgebraicIndependent.of_comp F.val hind
  let A := HeightOneSpectrum.valuationSubringAtPrime L w
  have hA : ∀ c : L, c ∈ A ↔ w.valuation L c ≤ 1 := fun c => by
    show c ∈ HeightOneSpectrum.valuationSubringAtPrime L w ↔ _
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff]
  let B := MvPolynomial (Fin g) A
  let ev : B →+* F := (MvPolynomial.aeval T').toRingHom.comp (MvPolynomial.map (algebraMap A L))
  have h_ratfunc_eval : ∀ b : B,
      ((ev b : F) : K) = MvPolynomial.aeval T (MvPolynomial.map (algebraMap A L) b) := fun b => by
    show F.val (MvPolynomial.aeval T' _) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have ev_injective : Function.Injective ev :=
    ((algebraicIndependent_iff_injective_aeval).1 h_alg_indep_8).comp
      (MvPolynomial.map_injective _ fun a b h => Subtype.ext h)
  have eval_in_o : ∀ b : B, ((ev b : F) : K) ∈ O := fun b => by
    rw [h_ratfunc_eval, height_one_integral_cond]
    intro d
    rw [MvPolynomial.coeff_map]
    exact (hA _).1 (b.coeff d).2
  let mvPolynomial_eval_eta : B →+* S :=
    { toFun := fun b => ⟨ev b, (hS _).2 (eval_in_o b)⟩
      map_one' := Subtype.ext (map_one ev)
      map_mul' := fun a b => Subtype.ext (map_mul ev a b)
      map_zero' := Subtype.ext (map_zero ev)
      map_add' := fun a b => Subtype.ext (map_add ev a b) }
  let : Algebra B S := mvPolynomial_eval_eta.toAlgebra
  have hunit : ∀ y : S, O.valuation ((y : F) : K) = 1 → IsUnit y := fun y hy => by
    have h0 : (y : F) ≠ 0 := fun h => by rw [h] at hy; simp at hy
    have hinv : (y : F)⁻¹ ∈ S := (hS _).2 (by
      rw [IntermediateField.coe_inv, ← O.valuation_le_one_iff, map_inv₀, hy, inv_one])
    exact ⟨⟨y, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
  let M : Submonoid B := (IsUnit.submonoid S).comap mvPolynomial_eval_eta
  have : IsLocalization M S := by
    refine ⟨fun m => m.2, fun x => ?_, fun {a b} h => ⟨1, by rw [ev_injective (congrArg Subtype.val h)]⟩⟩
    obtain ⟨r, hr, s, hs, hx⟩ := IntermediateField.mem_adjoin_iff_div.1 (x : F).2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, rfl⟩ := hs
    change ((x : F) : K) = MvPolynomial.aeval T p / MvPolynomial.aeval T q at hx
    by_cases hq : MvPolynomial.aeval T q = 0
    · refine ⟨(0, 1), ?_⟩
      have : x = 0 := Subtype.ext (Subtype.ext (by rw [hx, hq, div_zero]; rfl))
      rw [this, zero_mul, map_zero]
    obtain ⟨c, hc⟩ := complex_sign_to_zmod2 (MvPolynomial.aeval T q)
    have h_val_pos : O.valuation (MvPolynomial.aeval T q) ≠ 0 := (Valuation.ne_zero_iff _).2 hq
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hc
      exact h_val_pos hc
    let p' := MvPolynomial.C c⁻¹ * p
    let q' := MvPolynomial.C c⁻¹ * q
    have hq' : O.valuation (MvPolynomial.aeval T q') = 1 := by
      simp only [q', map_mul, MvPolynomial.aeval_C, map_inv₀]
      rw [← hc, inv_mul_cancel₀ h_val_pos]
    have hpq : MvPolynomial.aeval T p' = ((x : F) : K) * MvPolynomial.aeval T q' := by
      simp only [p', q', map_mul, MvPolynomial.aeval_C]
      rw [hx]
      field_simp
    have hp' : MvPolynomial.aeval T p' ∈ O := by
      rw [hpq]
      exact mul_mem ((hS x).1 x.2) ((O.valuation_le_one_iff _).1 hq'.le)
    have hlift : ∀ f : MvPolynomial (Fin g) L, MvPolynomial.aeval T f ∈ O →
        ∃ spec_inclusion_to_invertible_subalgebra : B, MvPolynomial.map (algebraMap A L) spec_inclusion_to_invertible_subalgebra = f := fun f hf => by
      have hfc := (height_one_integral_cond f).1 hf
      obtain ⟨spec_inclusion_to_invertible_subalgebra, hfB⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap A L) (x := f)).2 (fun a ha => by
        obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
        exact ⟨⟨_, (hA _).2 (hfc n)⟩, rfl⟩)
      exact ⟨spec_inclusion_to_invertible_subalgebra, hfB⟩
    obtain ⟨pB, h_not_in_ball⟩ := hlift p' hp'
    obtain ⟨rho_image_in_ball, h_choose_property⟩ := hlift q' ((O.valuation_le_one_iff _).1 hq'.le)
    have q_in_span_2 : rho_image_in_ball ∈ M := hunit (mvPolynomial_eval_eta rho_image_in_ball) (by
      show O.valuation ((ev rho_image_in_ball : F) : K) = 1
      rw [h_ratfunc_eval, h_choose_property]; exact hq')
    refine ⟨(pB, ⟨rho_image_in_ball, q_in_span_2⟩), Subtype.ext (Subtype.ext ?_)⟩
    show ((x : F) : K) * ((ev rho_image_in_ball : F) : K) = ((ev pB : F) : K)
    rw [h_ratfunc_eval, h_ratfunc_eval, h_not_in_ball, h_choose_property, hpq]
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  have : IsScalarTower (𝓞 L) B S := IsScalarTower.of_algebraMap_eq fun r => Subtype.ext (Subtype.ext (by
    show algebraMap (𝓞 L) K r = ((ev (algebraMap (𝓞 L) B r) : F) : K)
    rw [h_ratfunc_eval, MvPolynomial.algebraMap_apply, MvPolynomial.map_C, MvPolynomial.aeval_C,
      ← IsScalarTower.algebraMap_apply (𝓞 L) A L, ← IsScalarTower.algebraMap_apply (𝓞 L) L K]))
  let : Algebra A S := (mvPolynomial_eval_eta.comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (𝓞 L) A S := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply (𝓞 L) B S, IsScalarTower.algebraMap_apply (𝓞 L) A B]
    rfl
  have : Algebra.EssFiniteType (𝓞 L) A :=
    Algebra.EssFiniteType.of_isLocalization (S := A) w.asIdeal.primeCompl
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization (S := S) M
  have : Algebra.EssFiniteType (𝓞 L) B := Algebra.EssFiniteType.comp (𝓞 L) A B
  have : Algebra.FormallyEtale (𝓞 L) A := Algebra.FormallyEtale.of_isLocalization w.asIdeal.primeCompl
  have : Algebra.FormallyEtale B S := Algebra.FormallyEtale.of_isLocalization M
  have : Algebra.FormallySmooth (𝓞 L) B := Algebra.FormallySmooth.comp (𝓞 L) A B
  refine ⟨inferInstance, Algebra.EssFiniteType.comp (𝓞 L) B S, Algebra.FormallySmooth.comp (𝓞 L) B S,
    fun t ht => ?_⟩
  have htX : ∀ i, t i = algebraMap B S (MvPolynomial.X i) := fun i => Subtype.ext (Subtype.ext (by
    rw [ht i]
    show T i = ((ev (MvPolynomial.X i) : F) : K)
    rw [h_ratfunc_eval, MvPolynomial.map_X, MvPolynomial.aeval_X]))
  have hB : Submodule.span B (Set.range fun i =>
      KaehlerDifferential.D A B (MvPolynomial.X i)) = ⊤ := by
    have e : (fun i => KaehlerDifferential.D A B (MvPolynomial.X i)) =
        ⇑(KaehlerDifferential.mvPolynomialBasis A (Fin g)) :=
      funext fun i => (KaehlerDifferential.mvPolynomialBasis_apply A (Fin g) i).symm
    rw [e]
    exact (KaehlerDifferential.mvPolynomialBasis A (Fin g)).span_eq
  have hSA := kaehler_differential_span_preserved (R := A) (A := B) (B := S) (fun i => (MvPolynomial.X i : B)) hB
  have comap_witness := kaehler_differential_span_transfer (R := 𝓞 L) (A := A)
    (fun i => algebraMap B S (MvPolynomial.X i)) hSA
  have e : (fun i => KaehlerDifferential.D (𝓞 L) S (t i)) =
      fun i => KaehlerDifferential.D (𝓞 L) S (algebraMap B S (MvPolynomial.X i)) :=
    funext fun i => by rw [htX]
  rw [e]
  exact comap_witness

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.smooth_formally_etale_criteria
