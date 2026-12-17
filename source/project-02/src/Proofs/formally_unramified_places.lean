import Proofs.eventual_arithmetic_properties

open Polynomial NumberField Filter

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.generic_valuation_property

private lemma integral_element_has_squarefree_minpoly {F S : Type*} [Field F] [CommRing S] [Algebra F S]
    [IsReduced S] {x : S} (hx : IsIntegral F x) : Squarefree (minpoly F x) := by
  intro Q hQ
  obtain ⟨Q', hQ'⟩ := hQ
  have h0 : minpoly F x ≠ 0 := minpoly.ne_zero hx
  have house_zero_eq_zero_house_function_and_theta_polynomials : aeval x (Q * Q') = 0 := by
    apply IsReduced.eq_zero
    refine ⟨2, ?_⟩
    have hsq : (Q * Q') ^ 2 = minpoly F x * Q' := by rw [hQ']; ring
    rw [← map_pow, hsq, map_mul, minpoly.aeval, zero_mul]
  have kernel_nonzero : Q * Q' ≠ 0 := by
    rintro h
    apply h0
    rw [hQ', mul_assoc, h, mul_zero]
  have hdvd : Q * (Q * Q') ∣ 1 * (Q * Q') := by
    rw [one_mul, ← mul_assoc, ← hQ']
    exact minpoly.dvd F x house_zero_eq_zero_house_function_and_theta_polynomials
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_right kernel_nonzero).1 hdvd)

private lemma separable_element_has_coprime_minpoly_derivative {F S : Type*} [Field F] [CharZero F]
    [CommRing S] [Algebra F S] [IsReduced S] [Module.Finite F S] (x : S) :
    ∃ P U V : F[X], P.Monic ∧ aeval x P = 0 ∧ U * P + V * derivative P = 1 := by
  have hx : IsIntegral F x := .of_finite F x
  obtain ⟨U, V, h⟩ : (minpoly F x).Separable :=
    PerfectField.separable_iff_squarefree.2 (integral_element_has_squarefree_minpoly hx)
  exact ⟨minpoly F x, U, V, minpoly.monic hx, minpoly.aeval F x, h⟩

private lemma finite_place_bound_cofinite {F : Type*} [Field F] [NumberField F] (c : F) :
    ∀ᶠ w : FinitePlace F in cofinite, w c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact Eventually.of_forall fun w => by simp
  · rw [eventually_cofinite]
    refine (FinitePlace.hasFiniteMulSupport hc).subset fun w hw => ?_
    rw [Function.mem_mulSupport]
    intro h
    exact hw h.le

private lemma aeval_quotient_comap_compat {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    (O : Subring F) (B : Subalgebra O R) (I : Ideal R) (p : F[X]) (hp : (p.coeffs : Set F) ⊆ O)
    (b : B) (h : aeval (Ideal.Quotient.mk I (b : R)) p = 0) :
    aeval (Ideal.Quotient.mkₐ O (I.comap B.val) b) (p.toSubring O hp) = 0 := by
  rw [aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap,
    ← aeval_algHom_apply, ← Ideal.Quotient.eq_zero_iff_mem, ← aeval_map_algebraMap F,
    show Polynomial.map (algebraMap O F) _ = p from map_toSubring p O hp, ← Ideal.Quotient.mkₐ_eq_mk F, ← aeval_algHom_apply]
  exact h

theorem eventually_formally_unramified_main : eventual_formally_unramified_property := by
  intro F R _ _ _ _ T I hI hfin
  classical
  have : IsReduced (R ⧸ I) := (Ideal.isRadical_iff_quotient_reduced I).1 hI
  choose P U V h_nat_degree_bound_3 bounded_integral_power_and_root h_bezout using fun t : R =>
    separable_element_has_coprime_minpoly_derivative (F := F) (Ideal.Quotient.mk I t)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w : FinitePlace F in cofinite, ∀ t ∈ T,
      ∀ c ∈ (P t).coeffs ∪ (U t).coeffs ∪ (V t).coeffs, w c ≤ 1 := by
    rw [eventually_all_finset]
    intro t _
    rw [eventually_all_finset]
    intro c _
    exact finite_place_bound_cofinite c
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with w hw O B hO hB
  subst hB
  set J := I.comap (Algebra.adjoin O (T : Set R)).val
  set f := Ideal.Quotient.mkₐ O J
  set s : Set (Algebra.adjoin O (T : Set R)) := Subtype.val ⁻¹' (T : Set R)
  have h_lift_bound_3 : ∀ t ∈ T, ∀ c ∈ (P t).coeffs ∪ (U t).coeffs ∪ (V t).coeffs, c ∈ O :=
    fun t ht c hc => (hO c).2 (hw t ht c hc)
  have hgen : ∀ b ∈ s, ∃ p q : O[X], p.Monic ∧ aeval (f b) p = 0 ∧
      aeval (f b) q * aeval (f b) (derivative p) = 1 := by
    intro b hb
    have hb' : (b : R) ∈ T := hb
    have hP : ((P b).coeffs : Set F) ⊆ O := fun c hc => h_lift_bound_3 b hb' c (by simp_all)
    have hU : ((U b).coeffs : Set F) ⊆ O := fun c hc => h_lift_bound_3 b hb' c (by simp_all)
    have hV : ((V b).coeffs : Set F) ⊆ O := fun c hc => h_lift_bound_3 b hb' c (by simp_all)
    have hrel : (U b).toSubring O hU * (P b).toSubring O hP +
        (V b).toSubring O hV * derivative ((P b).toSubring O hP) = 1 := by
      apply Polynomial.map_injective O.subtype Subtype.val_injective
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, ← derivative_map,
        map_toSubring]
      exact h_bezout b
    have h_aeval_zero_23 := aeval_quotient_comap_compat O _ I (P b) hP b (bounded_integral_power_and_root b)
    refine ⟨(P b).toSubring O hP, (V b).toSubring O hV, (monic_toSubring _ _ _).2 (h_nat_degree_bound_3 b),
      h_aeval_zero_23, ?_⟩
    have := congrArg (aeval (f b)) hrel
    rwa [map_add, map_mul, map_mul, h_aeval_zero_23, mul_zero, zero_add, map_one] at this
  have hfinite : (f '' s).Finite :=
    ((T.finite_toSet).preimage Subtype.val_injective.injOn).image f
  have htop : Algebra.adjoin O (f '' s) = ⊤ := by
    rw [← AlgHom.map_adjoin, Algebra.adjoin_adjoin_coe_preimage, Algebra.map_top,
      AlgHom.range_eq_top]
    exact Ideal.Quotient.mkₐ_surjective O J
  constructor
  · rw [Module.finite_def, ← Algebra.top_toSubmodule, ← htop]
    refine fg_adjoin_of_finite hfinite ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨p, -, hp, bounded_integral_power_and_root, -⟩ := hgen b hb
    exact ⟨p, hp, by rwa [← aeval_def]⟩
  · rw [Algebra.formallyUnramified_iff]
    have hD : KaehlerDifferential.D O (Algebra.adjoin O (T : Set R) ⧸ J) = 0 := by
      refine Derivation.ext_of_adjoin_eq_top _ htop ?_
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨p, q, -, bounded_integral_power_and_root, hunit⟩ := hgen b hb
      have h := (KaehlerDifferential.D O _).map_aeval p (f b)
      rw [bounded_integral_power_and_root, map_zero] at h
      show KaehlerDifferential.D O _ (f b) = 0
      rw [← one_smul (Algebra.adjoin O (T : Set R) ⧸ J) (KaehlerDifferential.D O _ (f b)), ← hunit, mul_smul, ← h, smul_zero]
    have h_deformation := KaehlerDifferential.span_range_derivation O (Algebra.adjoin O (T : Set R) ⧸ J)
    rw [hD] at h_deformation
    simp at h_deformation
    refine ⟨fun a b => ?_⟩
    have ha : a ∈ (⊥ : Submodule (Algebra.adjoin O (T : Set R) ⧸ J) _) := h_deformation ▸ Submodule.mem_top
    have hb : b ∈ (⊥ : Submodule (Algebra.adjoin O (T : Set R) ⧸ J) _) := h_deformation ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at ha hb
    rw [ha, hb]

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.generic_valuation_property
