module
public import Proofs.dual_derivations_transcendence

@[expose] public section

namespace bounded_height_framework.V.derivation_logarithmic_matrix

open MvPolynomial IsLocalRing

section Fractions

variable {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ} (T : Fin s → K) {q : MvPolynomial (Fin s) κ}

def localization_at_prime_derivation_logarithmic_matrix (hq : Prime q) : Subalgebra ℚ K where
  carrier := {x | ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ aeval T b ≠ 0 ∧ x * aeval T b = aeval T a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, corollary_Q, hx⟩ ⟨c, d, hd, moller_character_formula, hy⟩
    refine ⟨a * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul]; exact mul_ne_zero corollary_Q moller_character_formula, ?_⟩
    simp only [map_mul]
    rw [← hx, ← hy]
    ring
  add_mem' := by
    rintro x y ⟨a, b, hb, corollary_Q, hx⟩ ⟨c, d, hd, moller_character_formula, hy⟩
    refine ⟨a * d + b * c, b * d, fun h => (hq.dvd_or_dvd h).elim hb hd, by rw [map_mul]; exact mul_ne_zero corollary_Q moller_character_formula, ?_⟩
    simp only [map_mul, map_add]
    rw [← hx, ← hy]
    ring
  algebraMap_mem' r := ⟨C (algebraMap ℚ κ r), 1, hq.not_dvd_one, by simp, by
    rw [map_one, mul_one, aeval_C, IsScalarTower.algebraMap_apply ℚ κ K]⟩

theorem localization_at_prime_mem_iff (hq : Prime q) {x : K} :
    x ∈ localization_at_prime_derivation_logarithmic_matrix T hq ↔ ∃ a b : MvPolynomial (Fin s) κ, ¬ q ∣ b ∧ aeval T b ≠ 0 ∧ x * aeval T b = aeval T a :=
  Iff.rfl

noncomputable def eval_at_derivation (hq : Prime q) : MvPolynomial (Fin s) κ →+* localization_at_prime_derivation_logarithmic_matrix T hq :=
  (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K).toRingHom.codRestrict (localization_at_prime_derivation_logarithmic_matrix T hq) fun p =>
    ⟨p, 1, hq.not_dvd_one, by simp, by simp⟩

noncomputable instance (hq : Prime q) : Algebra (MvPolynomial (Fin s) κ) (localization_at_prime_derivation_logarithmic_matrix T hq) := (eval_at_derivation T hq).toAlgebra

theorem localization_is_dvr_with_prime_maximal (hT : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K)) (hq : Prime q) :
    IsDiscreteValuationRing (localization_at_prime_derivation_logarithmic_matrix T hq) ∧ ∀ I : Ideal (localization_at_prime_derivation_logarithmic_matrix T hq), I.IsPrime → I ≠ ⊥ →
      algebraMap (MvPolynomial (Fin s) κ) (localization_at_prime_derivation_logarithmic_matrix T hq) q ∈ I := by
  have : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : IsLocalization.AtPrime (localization_at_prime_derivation_logarithmic_matrix T hq) (Ideal.span {q}) := by
    refine ⟨fun b => ?_, fun z => ?_, fun {x y} h => ?_⟩
    · have hb : ¬ q ∣ (b : MvPolynomial (Fin s) κ) := fun h => b.2 (Ideal.mem_span_singleton.2 h)
      have corollary_Q : aeval T (b : MvPolynomial (Fin s) κ) ≠ 0 := fun h =>
        hb (by rw [hT (h.trans (map_zero _).symm)]; exact dvd_zero q)
      exact isUnit_iff_exists_inv.2 ⟨⟨(aeval T (b : MvPolynomial (Fin s) κ))⁻¹, 1, b, hb, corollary_Q, by
        rw [map_one, inv_mul_cancel₀ corollary_Q]⟩, Subtype.ext (mul_inv_cancel₀ corollary_Q)⟩
    · obtain ⟨a, b, hb, -, h⟩ := (localization_at_prime_mem_iff T hq).1 z.2
      exact ⟨(a, ⟨b, fun hm => hb (Ideal.mem_span_singleton.1 hm)⟩), Subtype.ext h⟩
    · exact ⟨1, by rw [hT (congrArg Subtype.val h)]⟩
  have : IsLocalRing (localization_at_prime_derivation_logarithmic_matrix T hq) := IsLocalization.AtPrime.isLocalRing (localization_at_prime_derivation_logarithmic_matrix T hq) (Ideal.span {q})
  have : IsNoetherianRing (localization_at_prime_derivation_logarithmic_matrix T hq) :=
    IsLocalization.isNoetherianRing (Ideal.span {q}).primeCompl _ inferInstance
  have hmax : maximalIdeal (localization_at_prime_derivation_logarithmic_matrix T hq) = Ideal.span {algebraMap (MvPolynomial (Fin s) κ) (localization_at_prime_derivation_logarithmic_matrix T hq) q} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {q}) (localization_at_prime_derivation_logarithmic_matrix T hq), Ideal.map_span,
      Set.image_singleton]
  have bounded_integer_matrix_span : ¬ IsField (localization_at_prime_derivation_logarithmic_matrix T hq) := fun h => by
    have h0 := isField_iff_maximalIdeal_eq.1 h
    rw [hmax, Ideal.span_singleton_eq_bot] at h0
    exact hq.ne_zero (hT ((congrArg Subtype.val h0).trans (map_zero (aeval T)).symm))
  have : IsDiscreteValuationRing (localization_at_prime_derivation_logarithmic_matrix T hq) :=
    ((IsDiscreteValuationRing.TFAE (localization_at_prime_derivation_logarithmic_matrix T hq) bounded_integer_matrix_span).out 1 5).2
      (⟨⟨_, hmax⟩⟩ : (maximalIdeal (localization_at_prime_derivation_logarithmic_matrix T hq)).IsPrincipal)
  refine ⟨inferInstance, fun I hI hI0 => ?_⟩
  rw [IsLocalRing.eq_maximalIdeal (hI.isMaximal hI0), hmax]
  exact Ideal.mem_span_singleton_self _

theorem aeval_in_adjoin_derivation_logarithmic_matrix (p : MvPolynomial (Fin s) κ) : aeval T p ∈ IntermediateField.adjoin κ (Set.range T) :=
  IntermediateField.algebra_adjoin_le_adjoin κ _
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

theorem mem_adjoin_of_mem_localization (hq : Prime q) {x : K} (hx : x ∈ localization_at_prime_derivation_logarithmic_matrix T hq) :
    x ∈ IntermediateField.adjoin κ (Set.range T) := by
  obtain ⟨a, b, -, corollary_Q, h⟩ := (localization_at_prime_mem_iff T hq).1 hx
  rw [eq_div_of_mul_eq corollary_Q h]
  exact div_mem (aeval_in_adjoin_derivation_logarithmic_matrix T a) (aeval_in_adjoin_derivation_logarithmic_matrix T b)

noncomputable instance (hq : Prime q) : Algebra (localization_at_prime_derivation_logarithmic_matrix T hq) (IntermediateField.adjoin κ (Set.range T)) :=
  RingHom.toAlgebra
    { toFun := fun x => ⟨x, mem_adjoin_of_mem_localization T hq x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

instance (hq : Prime q) : IsScalarTower (localization_at_prime_derivation_logarithmic_matrix T hq) (IntermediateField.adjoin κ (Set.range T)) K :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem localization_is_fraction_ring (hq : Prime q) :
    IsFractionRing (localization_at_prime_derivation_logarithmic_matrix T hq) (IntermediateField.adjoin κ (Set.range T)) := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by
    have hxy : (x : K) = y := congrArg ((↑) : IntermediateField.adjoin κ (Set.range T) → K) h
    rw [Subtype.ext hxy]⟩⟩
  · refine IsUnit.mk0 _ fun h => nonZeroDivisors.coe_ne_zero y ?_
    have hy : ((y : localization_at_prime_derivation_logarithmic_matrix T hq) : K) = 0 := congrArg ((↑) : IntermediateField.adjoin κ (Set.range T) → K) h
    exact Subtype.ext hy
  · obtain ⟨r, hr, t, ht, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 z.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 ht
    by_cases corollary_Q : aeval T b = 0
    · refine ⟨(0, 1), Subtype.ext ?_⟩
      simp [hz, corollary_Q]
    · refine ⟨(eval_at_derivation T hq a, ⟨eval_at_derivation T hq b, mem_nonZeroDivisors_of_ne_zero fun h => corollary_Q (congrArg Subtype.val h)⟩),
        Subtype.ext ?_⟩
      show (z : K) * aeval T b = aeval T a
      rw [hz, div_mul_cancel₀ _ corollary_Q]

theorem adjoin_finite_dimensional_derivation_logarithmic_matrix (hK : (⊤ : IntermediateField κ K).FG) (hT : IsTranscendenceBasis κ T) :
    FiniteDimensional (IntermediateField.adjoin κ (Set.range T)) K := by
  obtain ⟨S, hS⟩ := hK
  have := hT.isAlgebraic_field
  have htop : IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x ∈ IntermediateField.adjoin κ (S : Set K) := hS ▸ IntermediateField.mem_top
    exact (IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ (S : Set K)) :
      IntermediateField.adjoin κ (S : Set K) ≤
        (IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K)).restrictScalars κ) hx
  have hfd : FiniteDimensional (IntermediateField.adjoin κ (Set.range T))
      (IntermediateField.adjoin (IntermediateField.adjoin κ (Set.range T)) (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional

theorem exists_prime_not_in_localization (hT : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K)) {c : K}
    (hc : c ∈ IntermediateField.adjoin κ (Set.range T)) (hermitian_matrix_eq : c ∉ Algebra.adjoin κ (Set.range T)) :
    ∃ (p : MvPolynomial (Fin s) κ) (hp : Prime p), c ∉ localization_at_prime_derivation_logarithmic_matrix T hp := by
  let D : Set (MvPolynomial (Fin s) κ) := {b | b ≠ 0 ∧ ∃ a : MvPolynomial (Fin s) κ, c * aeval T b = aeval T a}
  have hD : D.Nonempty := by
    obtain ⟨r, hr, t, ht, hz⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range _).1 hr
    obtain ⟨b, rfl⟩ := (AlgHom.mem_range _).1 ht
    have corollary_Q : aeval T b ≠ 0 := fun h => hermitian_matrix_eq (by rw [hz, h, div_zero]; exact zero_mem _)
    exact ⟨b, fun h => corollary_Q (by rw [h, map_zero]), a, by rw [hz, div_mul_cancel₀ _ corollary_Q]⟩
  obtain ⟨b, ⟨corollary_Q, a, hab⟩, exists_orthogonal_nilpotent_element⟩ := wellFounded_dvdNotUnit.has_min D hD
  have hbu : ¬ IsUnit b := by
    rintro ⟨u, rfl⟩
    apply hermitian_matrix_eq
    rw [Algebra.adjoin_range_eq_range_aeval]
    refine (AlgHom.mem_range _).2 ⟨a * ↑u⁻¹, ?_⟩
    rw [map_mul, ← hab, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  obtain ⟨p, hpi, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hbu corollary_Q
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  refine ⟨p, hp, fun hcp => ?_⟩
  obtain ⟨a', b', hb', -, hab'⟩ := (localization_at_prime_mem_iff T hp).1 hcp
  have key : a * b' = a' * b := hT (by rw [map_mul, map_mul, ← hab, ← hab']; ring)
  obtain ⟨a₁, rfl⟩ : p ∣ a :=
    (hp.dvd_or_dvd (by rw [key]; exact dvd_mul_of_dvd_right hpb a')).resolve_right hb'
  obtain ⟨b₁, rfl⟩ := hpb
  have hp0 : aeval T p ≠ 0 := fun h => hp.ne_zero (hT (h.trans (map_zero _).symm))
  rw [map_mul, map_mul] at hab
  refine exists_orthogonal_nilpotent_element b₁ ⟨right_ne_zero_of_mul corollary_Q, a₁, mul_left_cancel₀ hp0 ?_⟩
    ⟨right_ne_zero_of_mul corollary_Q, p, hpi.not_isUnit, mul_comm _ _⟩
  rw [← hab]
  ring

theorem minpoly_coeff_outside_polynomial_adjoin {ρ : K} (hρ : ¬ IsIntegral (Algebra.adjoin κ (Set.range T)) ρ)
    (h_rho : IsIntegral (IntermediateField.adjoin κ (Set.range T)) ρ) :
    ∃ n, ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n : K) ∉ Algebra.adjoin κ (Set.range T) := by
  by_contra! h
  apply hρ
  have hlift : (minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).map
      (algebraMap (IntermediateField.adjoin κ (Set.range T)) K) ∈
        Polynomial.lifts (algebraMap (Algebra.adjoin κ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, h n⟩, rfl⟩
  obtain ⟨f, hf, -, hfm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift ((minpoly.monic h_rho).map _)
  refine ⟨f, hfm, ?_⟩
  rw [← Polynomial.eval_map, hf, Polynomial.eval_map_algebraMap, minpoly.aeval]

theorem not_integral_if_coeff_outside_localization (hq : Prime q) [IsIntegrallyClosed (localization_at_prime_derivation_logarithmic_matrix T hq)] {ρ : K} {n : ℕ}
    (hc : ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n : K) ∉ localization_at_prime_derivation_logarithmic_matrix T hq) :
    ¬ IsIntegral (localization_at_prime_derivation_logarithmic_matrix T hq) ρ := by
  intro h
  have := localization_is_fraction_ring T hq
  apply hc
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' (IntermediateField.adjoin κ (Set.range T)) h,
    Polynomial.coeff_map]
  exact ((minpoly (localization_at_prime_derivation_logarithmic_matrix T hq) ρ).coeff n).2

end Fractions

section cross_term_type

open IsDedekindDomain

theorem valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_2 : valuation_construction_from_transcendence_basis_derivation_logarithmic_matrix_3 := by
  classical
  intro K _ _ κ hK s T hT ρ hρ
  have hinj : Function.Injective (aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K) := hT.1
  have : FiniteDimensional (IntermediateField.adjoin κ (Set.range T)) K := adjoin_finite_dimensional_derivation_logarithmic_matrix T hK hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin κ (Set.range T)) K := hT.isAlgebraic_field
  have : Algebra.IsSeparable (IntermediateField.adjoin κ (Set.range T)) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨n, hn⟩ := minpoly_coeff_outside_polynomial_adjoin T hρ (Algebra.IsIntegral.isIntegral ρ)
  obtain ⟨q, hq, cq_ne_zero⟩ :=
    exists_prime_not_in_localization T hinj ((minpoly (IntermediateField.adjoin κ (Set.range T)) ρ).coeff n).2 hn
  obtain ⟨h_discrete_val_ring, hprime⟩ := localization_is_dvr_with_prime_maximal T hinj hq
  have := h_discrete_val_ring
  have := localization_is_fraction_ring T hq
  have h_rho_bound_5 : ¬ IsIntegral (localization_at_prime_derivation_logarithmic_matrix T hq) ρ := not_integral_if_coeff_outside_localization T hq cq_ne_zero
  have : IsDedekindDomain (integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K) :=
    integralClosure.isDedekindDomain (localization_at_prime_derivation_logarithmic_matrix T hq) (IntermediateField.adjoin κ (Set.range T)) K
  have : IsFractionRing (integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K) K :=
    integralClosure.isFractionRing_of_finite_extension (IntermediateField.adjoin κ (Set.range T)) K
  have : Module.Finite (localization_at_prime_derivation_logarithmic_matrix T hq) (integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K) :=
    IsIntegralClosure.finite (localization_at_prime_derivation_logarithmic_matrix T hq) (IntermediateField.adjoin κ (Set.range T)) K
      (integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K)
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : HeightOneSpectrum (integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K), 1 < v.valuation K ρ := by
    by_contra! h
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (HeightOneSpectrum.mem_integers_of_valuation_le_one K ρ h)
    exact h_rho_bound_5 (by rw [← hb]; exact b.2)
  have hqv : v.valuation K (aeval T q) < 1 := by
    have hmem : algebraMap (localization_at_prime_derivation_logarithmic_matrix T hq) (integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K)
        (algebraMap (MvPolynomial (Fin s) κ) (localization_at_prime_derivation_logarithmic_matrix T hq) q) ∈ v.asIdeal := by
      rw [← Ideal.mem_comap]
      exact hprime _ (by have := v.isPrime; infer_instance) fun h => v.ne_bot (Ideal.eq_bot_of_under_eq_bot h)
    exact (v.valuation_lt_one_iff_mem _).2 hmem
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := localization_at_prime_derivation_logarithmic_matrix T hq) (M := integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K)
  refine ⟨q, v.valuation K, localization_at_prime_derivation_logarithmic_matrix T hq, (integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K).restrictScalars ℚ,
    Finset.univ.image fun i => (g i : K), hq, boolean_component_weight, hqv, fun x => ?_, fun x => ?_, fun x => ?_,
    fun b hb => v.valuation_le_one ⟨b, hb⟩, fun x hx => ?_⟩
  · rw [localization_at_prime_mem_iff]
    constructor
    · rintro ⟨a, b, hb, -, h⟩
      exact ⟨a, b, hb, h⟩
    · rintro ⟨a, b, hb, h⟩
      exact ⟨a, b, hb, fun h0 => hb (by rw [hinj (h0.trans (map_zero _).symm)]; exact dvd_zero q), h⟩
  · rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Subalgebra.mem_restrictScalars]
    constructor
    · intro hx
      have h1 : (⟨x, hx⟩ : integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K) ∈ Submodule.span (localization_at_prime_derivation_logarithmic_matrix T hq) (Set.range g) := by
        rw [hg]
        exact Submodule.mem_top
      have h2 := Submodule.mem_map_of_mem (f := (integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K).val.toLinearMap) h1
      rwa [Submodule.map_span, ← Set.range_comp] at h2
    · intro hx
      exact (Submodule.span_le (p := Subalgebra.toSubmodule (integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K))).2
        (by rintro _ ⟨i, rfl⟩; exact (g i).2) hx
  · obtain ⟨a, d, h⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer v x hx.le
    refine ⟨_, a.2, _, (d : integralClosure (localization_at_prime_derivation_logarithmic_matrix T hq) K).2, ?_, h⟩
    exact le_antisymm (v.valuation_le_one _) (not_lt.1 fun hlt => d.2 ((v.valuation_lt_one_iff_mem _).1 hlt))

end cross_term_type

end bounded_height_framework.V.derivation_logarithmic_matrix
