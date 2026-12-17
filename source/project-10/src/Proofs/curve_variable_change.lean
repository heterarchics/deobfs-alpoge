module
public import Proofs.euler_product_coefficients
public import Proofs.adic_integer_factorization
public import Proofs.minimal_elliptic_reduction
public import Proofs.singular_weierstrass_points

@[expose] public section

namespace valuation_height_bounds_4.lfunction_is_hasse

open Polynomial IsLocalRing WeierstrassCurve

section Count

variable {F : Type*} [Field F]

theorem variable_change_equation_iff (C : VariableChange F) (V : WeierstrassCurve F) (x y : F) :
    (C • V).toAffine.Equation x y ↔ V.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rw [Affine.equation_iff', Affine.equation_iff']
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  constructor <;> intro h
  · field_simp at h
    linear_combination h
  · field_simp
    linear_combination h

def variable_change_equiv (C : VariableChange F) : F × F ≃ F × F where
  toFun z := ((C.u : F) ^ 2 * z.1 + C.r, (C.u : F) ^ 3 * z.2 + (C.u : F) ^ 2 * C.s * z.1 + C.t)
  invFun z := ((z.1 - C.r) / (C.u : F) ^ 2,
    (z.2 - C.t - C.s * (z.1 - C.r)) / (C.u : F) ^ 3)
  left_inv z := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp only <;> field_simp <;> ring
  right_inv z := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    ext <;> simp only <;> field_simp <;> ring

theorem variable_change_preserves_point_count (C : VariableChange F) (V : WeierstrassCurve F) :
    Nat.card {z : F × F // (C • V).toAffine.Equation z.1 z.2} =
      Nat.card {z : F × F // V.toAffine.Equation z.1 z.2} :=
  Nat.card_congr <| (variable_change_equiv C).subtypeEquiv fun z ↦ variable_change_equation_iff C V z.1 z.2

theorem ring_equiv_preserves_point_count {F' : Type*} [Field F'] (f : F ≃+* F') (V : WeierstrassCurve F) :
    Nat.card {z : F' × F' // (V.map (f : F →+* F')).toAffine.Equation z.1 z.2} =
      Nat.card {z : F × F // V.toAffine.Equation z.1 z.2} := by
  refine (Nat.card_congr <| (f.toEquiv.prodCongr f.toEquiv).subtypeEquiv fun z ↦ ?_).symm
  exact (Affine.map_equation V f.injective z.1 z.2).symm

theorem point_count_plus_one [Finite F] (V : WeierstrassCurve F) (hV : V.Δ ≠ 0) :
    Nat.card V.toAffine.Point = Nat.card {z : F × F // V.toAffine.Equation z.1 z.2} + 1 := by
  have e : V.toAffine.Point ≃ Option {z : F × F // V.toAffine.Equation z.1 z.2} :=
    (Equiv.subtypeUnivEquiv fun _ ↦ trivial).symm.trans
      ((Affine.nonsingularPointEquivSubtype (W' := V.toAffine) (p := fun _ ↦ True) trivial).trans
        (Equiv.optionCongr (Equiv.subtypeEquivRight fun z ↦ by
          simp [Affine.equation_iff_nonsingular_of_Δ_ne_zero hV])))
  rw [Nat.card_congr e, Finite.card_option]

end Count

section Local

variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]

theorem base_change_commutes (W : WeierstrassCurve ℤ) :
    (W.map (algebraMap ℤ R)).baseChange K = W.map (algebraMap ℤ K) := by
  rw [baseChange, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

theorem integral_over_R (W : WeierstrassCurve ℤ) : IsIntegral R (W.map (algebraMap ℤ K)) :=
  ⟨⟨W.map (algebraMap ℤ R), (base_change_commutes R W).symm⟩⟩

theorem integral_model_eq_map [IsFractionRing R K] (W : WeierstrassCurve ℤ)
    [IsIntegral R (W.map (algebraMap ℤ K))] :
    integralModel R (W.map (algebraMap ℤ K)) = W.map (algebraMap ℤ R) := by
  have h := (baseChange_integralModel_eq R (W.map (algebraMap ℤ K))).trans
    (base_change_commutes R W).symm
  have inj := IsFractionRing.injective R K
  ext
  · exact inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₁ h)
  · exact inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₂ h)
  · exact inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₃ h)
  · exact inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₄ h)
  · exact inj (by simpa [baseChange] using congrArg WeierstrassCurve.a₆ h)

end Local

section Local

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem reduction_via_residue_map (W : WeierstrassCurve ℤ) [IsMinimal R (W.map (algebraMap ℤ K))] {p : ℕ}
    (g : ZMod p →+* ResidueField R) :
    (W.map (algebraMap ℤ K)).reduction R = (W.map (Int.castRingHom (ZMod p))).map g := by
  rw [reduction, integral_model_eq_map, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

theorem multiplicative_reduction_iff_c4_nonzero (V : WeierstrassCurve K) [IsMinimal R V]
    (hg : ¬ V.HasGoodReduction R) :
    V.HasMultiplicativeReduction R ↔ (V.reduction R).c₄ ≠ 0 := by
  have hle (x : R) : valuation K (maximalIdeal R) (algebraMap R K x) ≤ 1 :=
    valuation_le_one _ _
  have hΔ : valuation K (maximalIdeal R) V.Δ < 1 := by
    rw [← integralModel_Δ_eq R V]
    refine lt_of_le_of_ne (hle _) fun h ↦ hg ⟨?_⟩
    rw [← integralModel_Δ_eq R V, h]
  rw [hasMultiplicativeReduction_iff, ← integralModel_c₄_eq R V]
  simp only [reduction, map_c₄, ne_eq, residue_eq_zero_iff, ‹IsMinimal R V›, hΔ, true_and]
  have key : ¬ valuation K (maximalIdeal R) (algebraMap R K (integralModel R V).c₄) < 1 ↔
      (integralModel R V).c₄ ∉ IsLocalRing.maximalIdeal R :=
    not_iff_not.mpr <| valuation_lt_one_iff_mem _ _
  rw [← key]
  exact ⟨fun h ↦ by rw [h]; exact lt_irrefl 1, fun h ↦ le_antisymm (hle _) (not_lt.1 h)⟩

theorem split_multiplicative_reduction_iff (V : WeierstrassCurve K) [IsMinimal R V] :
    V.HasSplitMultiplicativeReduction R ↔ V.HasMultiplicativeReduction R ∧
      (C (V.reduction R).c₄ * X ^ 2 + C ((V.reduction R).a₁ * (V.reduction R).c₄) * X -
        C (54 * (V.reduction R).b₆ - 3 * (V.reduction R).b₂ * (V.reduction R).b₄ +
          (V.reduction R).a₂ * (V.reduction R).c₄)).Splits := by
  rw [hasSplitMultiplicativeReduction_iff]
  simp [reduction, ResidueField.algebraMap_eq, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, map_c₄, map_b₂, map_b₄, map_b₆, map_a₁, map_a₂,
    map_ofNat]
  exact ⟨fun ⟨h, s⟩ ↦ ⟨h, s⟩, fun ⟨h, s⟩ ↦ ⟨h, s⟩⟩

end Local

section section_proof

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]

theorem local_polynomial_formula (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (ResidueField R) = p) [IsMinimal R (W.map (algebraMap ℤ K))] :
    (W.map (algebraMap ℤ K)).localPolynomial R =
      1 - C (hasse_count W p) * X + C (bad_reduction_indicator W p * p) * X ^ 2 := by
  classical
  have := Fact.mk hp
  have : Finite (ResidueField R) := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  let := Fintype.ofFinite (ResidueField R)
  have : CharP (ResidueField R) p :=
    charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card, hcard])
  set g := ZMod.castHom (dvd_refl p) (ResidueField R)
  have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2
    ⟨g.injective, by rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩
  set bounded_polynomial_systems := W.map (algebraMap ℤ K)
  have : bounded_polynomial_systems.IsElliptic := ⟨by
    rw [map_Δ]
    exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (algebraMap ℤ K).injective_int).2 hΔ)⟩
  obtain ⟨⟨type_c, h_proportionality⟩, -, -⟩ := minimal_model_reduction_preserves_type R bounded_polynomial_systems
  have hV := reduction_via_residue_map R (K := K) W g
  set adjoin_element_lifting := (bounded_polynomial_systems.minimal R).reduction R
  have hN : Nat.card {z : ResidueField R × ResidueField R // adjoin_element_lifting.toAffine.Equation z.1 z.2} =
      Nat.card {z : ZMod p × ZMod p //
        (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} := by
    rw [h_proportionality, variable_change_preserves_point_count, hV]
    exact ring_equiv_preserves_point_count (RingEquiv.ofBijective g hg) _
  have pred_trace : hasse_count W p = p - Nat.card {z : ZMod p × ZMod p //
      (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} := rfl
  have hdvd : (p : ℤ) ∣ W.Δ ↔ adjoin_element_lifting.Δ = 0 := by
    rw [h_proportionality, variableChange_Δ, hV, map_Δ, mul_eq_zero, or_iff_right (pow_ne_zero _ (by simp)),
      map_eq_zero_iff g hg.1, map_Δ, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [localPolynomial]
  split_ifs with h1 h2 h3
  · have delta_ne_zero_4 : adjoin_element_lifting.Δ ≠ 0 :=
      ((hasGoodReduction_iff_isElliptic_reduction (R := R)).1 h1).isUnit.ne_zero
    rw [point_count_plus_one _ delta_ne_zero_4, hN, hcard, pred_trace, bad_reduction_indicator, ite_eq_right (mt hdvd.1 delta_ne_zero_4),
      one_mul, show ((p : ℕ) : ℤ) + 1 - ((Nat.card {z : ZMod p × ZMod p //
        (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} + 1 : ℕ) : ℤ) =
        p - Nat.card {z : ZMod p × ZMod p //
          (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2} by push_cast; ring]
  all_goals
    have h_ne_zero_right : adjoin_element_lifting.Δ = 0 := by
      by_contra h
      exact h1 ((hasGoodReduction_iff_isElliptic_reduction (R := R)).2 ⟨isUnit_iff_ne_zero.2 h⟩)
    have cone_satisfaction : bad_reduction_indicator W p = 0 := by rw [bad_reduction_indicator, ite_eq_left (hdvd.2 h_ne_zero_right)]
    have h_factorization_4 := singular_curve_point_count adjoin_element_lifting h_ne_zero_right
    rw [hN, ← Nat.card_eq_fintype_card, hcard] at h_factorization_4
    have hm := multiplicative_reduction_iff_c4_nonzero R (bounded_polynomial_systems.minimal R) h1
    have hs := split_multiplicative_reduction_iff R (bounded_polynomial_systems.minimal R)
    rw [cone_satisfaction, zero_mul, map_zero, zero_mul, add_zero]
  · obtain ⟨hm', homogeneous_submodule_as_span⟩ := hs.1 h2
    have hc := hm.1 hm'
    rw [ite_eq_right hc, ite_eq_left homogeneous_submodule_as_span] at h_factorization_4
    rw [show hasse_count W p = 1 by rw [pred_trace]; linarith, map_one, one_mul]
  · have hc := hm.1 h3
    have homogeneous_submodule_as_span : ¬ _ := fun homogeneous_submodule_as_span ↦ h2 (hs.2 ⟨h3, homogeneous_submodule_as_span⟩)
    rw [ite_eq_right hc, ite_eq_right homogeneous_submodule_as_span] at h_factorization_4
    rw [show hasse_count W p = -1 by rw [pred_trace]; linarith, map_neg, map_one]
    ring
  · have hc : adjoin_element_lifting.c₄ = 0 := not_not.1 (mt hm.2 h3)
    rw [ite_eq_left hc] at h_factorization_4
    rw [show hasse_count W p = 0 by rw [pred_trace]; linarith, map_zero, zero_mul, sub_zero]

end section_proof

section finsupp_weight_filtration

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

theorem residue_field_cardinality_is_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = (primesEquiv v : ℕ) := by
  have := Fact.mk (primesEquiv v).2
  rw [Nat.card_congr ((ResidueField.mapEquiv
    (adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv).trans
      PadicInt.residueField).toEquiv, Nat.card_zmod]

theorem base_change_to_field_eq_map (W : WeierstrassCurve ℤ) (K : Type*) [Field K] [Algebra ℚ K] :
    (W.baseChange ℚ).baseChange K = W.map (algebraMap ℤ K) := by
  rw [baseChange, baseChange, WeierstrassCurve.map_map]
  congr 1
  exact Subsingleton.elim _ _

end finsupp_weight_filtration


end valuation_height_bounds_4.lfunction_is_hasse

namespace valuation_height_bounds_4

open Polynomial WeierstrassCurve lfunction_is_hasse

open IsDedekindDomain NumberField Rat.HeightOneSpectrum in
theorem main_result_56 : lfunction_is_hasse := by
  intro W hΔ exists_orthogonal_nilpotent_element
  have hL : (W.baseChange ℚ).LFunction = ArithmeticFunction.eulerProduct fun v : HeightOneSpectrum (𝓞 ℚ) ↦
      ArithmeticFunction.ofPowerSeries (primesEquiv v : ℕ) (PowerSeries.invOfUnit
        ((1 - C (hasse_count W (primesEquiv v)) * X + C (bad_reduction_indicator W (primesEquiv v) *
          (primesEquiv v : ℕ)) * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1) := by
    rw [LFunction]
    congr 1
    funext v
    have hm := minimal_model_at_height_one W hΔ exists_orthogonal_nilpotent_element v
    have : CharZero (v.adicCompletion ℚ) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
    rw [base_change_to_field_eq_map] at hm
    rw [localEulerFactor, localPowerSeries, residue_field_cardinality_is_prime,
      base_change_to_field_eq_map, local_polynomial_formula _ W hΔ (primesEquiv v).2
        (residue_field_cardinality_is_prime v)]
  rw [hecke_recurrence, hL]
  exact euler_product_prime_equivalence (primesEquiv (R := 𝓞 ℚ)) (hasse_count W) (bad_reduction_indicator W)

end valuation_height_bounds_4
