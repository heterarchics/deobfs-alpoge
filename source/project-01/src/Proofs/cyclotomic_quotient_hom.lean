module
public import Proofs.cyclotomic_integrality
public import Proofs.parity_map_radical_nonvanishing
public import Proofs.etale_localization
public import Proofs.etale_integrally_closed_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

abbrev frame_to_pair (M : ℕ) (f : Frame g M) : generated_subalgebra_closure g M :=
  ⟨frame_polynomial_gaussian_theta_transformations M f, frame_product_in_lattice M f⟩

abbrev element_to_pair (M : ℕ) (a : derivation_rank_kernel_structure g M) : generated_subalgebra_closure g M :=
  ⟨theta_series_with_characteristic M a, eisenstein_series_in_lattice M a⟩

private def quotient_alg_hom_cyclotomic_quotient_ring_construction (g M : ℕ) : generated_subalgebra_closure g M →ₐ[ℚ] fraction_ring_of_integral_domain g :=
  (IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)).comp (generated_subalgebra_closure g M).val

private theorem alg_hom_to_localization_eq_algebra_map (r : generated_subalgebra_closure g M) :
    quotient_alg_hom_cyclotomic_quotient_ring_construction g M r = algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) r.1 := rfl

private theorem quotient_alg_hom_injective (g M : ℕ) : Function.Injective (quotient_alg_hom_cyclotomic_quotient_ring_construction g M) :=
  (IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)).comp Subtype.val_injective

private theorem quotient_hom_image_in_cyclotomic_image (r : generated_subalgebra_closure g M) : quotient_alg_hom_cyclotomic_quotient_ring_construction g M r ∈ cyclotomic_subalgebra_image g M :=
  ⟨r.1, r.2, rfl⟩

private theorem etale_composed_with_iso {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (hf : f.Etale) (e : S ≃+* T) : (e.toRingHom.comp f).Etale := by
  algebraize [f, e.toRingHom.comp f]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

private theorem finite_adjoin_generators_exist (hfin : finite_generation_property_gaussian_theta_transformations g M) :
    ∃ s : Set (generated_subalgebra_closure g M), s.Finite ∧ Algebra.adjoin ℚ s = ⊤ := by
  obtain ⟨s, hs⟩ := hfin
  refine ⟨Subtype.val ⁻¹' (s : Set (localized_ring_gaussian_theta_transformations g)) ∪ Set.range (element_to_pair M), ?_, ?_⟩
  · exact (s.finite_toSet.preimage Subtype.val_injective.injOn).union (Set.finite_range _)
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hr : r.1 ∈ (Algebra.adjoin ℚ (Subtype.val ⁻¹' (s : Set (localized_ring_gaussian_theta_transformations g)) ∪
      Set.range (element_to_pair M))).map (generated_subalgebra_closure g M).val := by
    rw [← Algebra.adjoin_image]
    have hmem : r.1 ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M)))
        (s : Set (localized_ring_gaussian_theta_transformations g)) := by
      have h := r.2
      rw [← SetLike.mem_coe, hs] at h
      exact h
    suffices h : ∀ z ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (theta_series_with_characteristic (g := g) M)))
        (s : Set (localized_ring_gaussian_theta_transformations g)), z ∈ Algebra.adjoin ℚ (Subtype.val '' (Subtype.val ⁻¹' (s : Set (localized_ring_gaussian_theta_transformations g)) ∪
          Set.range (element_to_pair M))) from h _ hmem
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      have hyR : y ∈ generated_subalgebra_closure g M := by
        rw [← SetLike.mem_coe, hs]
        exact Submodule.subset_span hy
      exact Algebra.subset_adjoin ⟨⟨y, hyR⟩, Or.inl hy, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a y _ hy =>
      rw [Algebra.smul_def]
      refine mul_mem (Algebra.adjoin_mono ?_ a.2) hy
      rintro _ ⟨c, rfl⟩
      exact ⟨element_to_pair M c, Or.inr ⟨c, rfl⟩, rfl⟩
  obtain ⟨r', hr', he⟩ := hr
  obtain rfl : r' = r := Subtype.ext he
  exact hr'

private theorem alg_hom_to_localization_map_zero : quotient_alg_hom_cyclotomic_quotient_ring_construction g M 0 = 0 := map_zero (quotient_alg_hom_cyclotomic_quotient_ring_construction g M)

private theorem alg_hom_to_localization_map_add (a b : generated_subalgebra_closure g M) : quotient_alg_hom_cyclotomic_quotient_ring_construction g M (a + b) = quotient_alg_hom_cyclotomic_quotient_ring_construction g M a + quotient_alg_hom_cyclotomic_quotient_ring_construction g M b :=
  map_add (quotient_alg_hom_cyclotomic_quotient_ring_construction g M) a b

private theorem map_mul_is_mul (a b : generated_subalgebra_closure g M) : quotient_alg_hom_cyclotomic_quotient_ring_construction g M (a * b) = quotient_alg_hom_cyclotomic_quotient_ring_construction g M a * quotient_alg_hom_cyclotomic_quotient_ring_construction g M b :=
  map_mul (quotient_alg_hom_cyclotomic_quotient_ring_construction g M) a b

private theorem alg_hom_to_localization_map_pow (a : generated_subalgebra_closure g M) (k : ℕ) : quotient_alg_hom_cyclotomic_quotient_ring_construction g M (a ^ k) = quotient_alg_hom_cyclotomic_quotient_ring_construction g M a ^ k :=
  map_pow (quotient_alg_hom_cyclotomic_quotient_ring_construction g M) a k

private theorem subsingleton_ring_hom_etale {P S : Type*} [CommRing P] [CommRing S] [Subsingleton S] (φ : P →+* S) :
    φ.Etale := by
  let : Algebra P S := φ.toAlgebra
  have : IsLocalization.Away (0 : P) S :=
    IsLocalization.Away.mk 0 (isUnit_of_subsingleton _) (fun _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩)
      (fun _ _ _ ↦ ⟨1, by simp⟩)
  exact Algebra.Etale.of_isLocalizationAway (0 : P)

private theorem etale_localization_away_unit_transfer {R ι : Type*} [CommRing R] [Algebra ℚ R] {u t : R} (hu : IsUnit u)
    (x : ι → R)
    (h : (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away (u * t)).toRingHom.Etale) :
    (aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away t).toRingHom.Etale := by
  have : IsLocalization.Away (u * t) (Localization.Away t) :=
    IsLocalization.Away.of_associated (r := t) ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
  let e₀ := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t)) (Localization.Away t)
  let e := e₀.restrictScalars ℚ
  have hcomp : e.toAlgHom.comp (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i)) =
      aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      exact e₀.commutes (x i)
  rw [← hcomp]
  exact etale_composed_with_iso h e.toRingEquiv

private theorem alg_hom_image_in_adjoin_insert {s : Set (generated_subalgebra_closure g M)} (h_adjoin_top : Algebra.adjoin ℚ s = ⊤)
    (t' : fraction_ring_of_integral_domain g) (c : generated_subalgebra_closure g M) :
    quotient_alg_hom_cyclotomic_quotient_ring_construction g M c ∈ Algebra.adjoin ℚ (insert t' (quotient_alg_hom_cyclotomic_quotient_ring_construction g M '' s)) := by
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_image, h_adjoin_top]
  exact ⟨c, Algebra.mem_top, rfl⟩

private theorem matrix_det_eq_alg_hom_discriminant (f : Frame g M) :
    (Matrix.of fun a j ↦ scaled_partial_derivative_gaussian_theta_transformations (g := g) a (quotient_alg_hom_cyclotomic_quotient_ring_construction g M (element_to_pair M (f j)))).det =
      quotient_alg_hom_cyclotomic_quotient_ring_construction g M (frame_to_pair M f) :=
  derivation_matrix_determinant_identity_gaussian_theta_transformations fun j ↦ theta_series_with_characteristic M (f j)

private theorem update_col_det_in_adjoin {s : Set (generated_subalgebra_closure g M)} (h_adjoin_top : Algebra.adjoin ℚ s = ⊤)
    (t' : fraction_ring_of_integral_domain g) (f : Frame g M) (y : generated_subalgebra_closure g M) (i : extended_domain_as_option g) :
    ((Matrix.of fun a j ↦ scaled_partial_derivative_gaussian_theta_transformations (g := g) a (quotient_alg_hom_cyclotomic_quotient_ring_construction g M (element_to_pair M (f j)))).updateCol i
      fun a ↦ scaled_partial_derivative_gaussian_theta_transformations a (quotient_alg_hom_cyclotomic_quotient_ring_construction g M y)).det ∈ Algebra.adjoin ℚ (insert t' (quotient_alg_hom_cyclotomic_quotient_ring_construction g M '' s)) := by
  have h_matrix_def : (Matrix.of fun a j ↦ scaled_partial_derivative_gaussian_theta_transformations (g := g) a
      (quotient_alg_hom_cyclotomic_quotient_ring_construction g M (element_to_pair M (f j)))).updateCol i (fun a ↦ scaled_partial_derivative_gaussian_theta_transformations a (quotient_alg_hom_cyclotomic_quotient_ring_construction g M y)) =
      Matrix.of fun a j ↦ scaled_partial_derivative_gaussian_theta_transformations a (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
        (Function.update (fun s ↦ theta_series_with_characteristic M (f s)) i y.1 j)) := by
    ext a j
    simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  rw [h_matrix_def, derivation_matrix_determinant_identity_gaussian_theta_transformations]
  exact alg_hom_image_in_adjoin_insert h_adjoin_top t' ⟨_, update_preserves_lattice y.2 f i⟩

private theorem etale_localization_exists_nonzero (hfin : finite_generation_property_gaussian_theta_transformations g M) (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M)
    (f : Frame g M) (h0 : frame_polynomial_gaussian_theta_transformations M f ≠ 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (aeval (fun i ↦ algebraMap (generated_subalgebra_closure g M)
      (Localization.Away (algebraMap ℚ (generated_subalgebra_closure g M) a * frame_to_pair M f)) (element_to_pair M (f i))) :
        MvPolynomial (extended_domain_as_option g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
  have kernel_nonzero : quotient_alg_hom_cyclotomic_quotient_ring_construction g M (frame_to_pair M f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))).mpr h0
  obtain ⟨s, hsfin, h_adjoin_top⟩ := finite_adjoin_generators_exist hfin
  exact derivation_lift_etale_smooth.etale_localization_main (A := ℚ) (K := ℚ) (H := fraction_ring_of_integral_domain g) (quotient_alg_hom_cyclotomic_quotient_ring_construction g M)
    (quotient_alg_hom_injective g M) s hsfin h_adjoin_top (frame_to_pair M f) (quotient_alg_hom_cyclotomic_quotient_ring_construction g M (frame_to_pair M f))⁻¹
    (mul_inv_cancel₀ kernel_nonzero) (fun i ↦ element_to_pair M (f i)) (fun i ↦ scaled_partial_derivative_gaussian_theta_transformations i)
    (quotient_alg_hom_cyclotomic_quotient_ring_construction g M (frame_to_pair M f))⁻¹ (Algebra.subset_adjoin (Set.mem_insert _ _))
    (by rw [matrix_det_eq_alg_hom_discriminant]; exact inv_mul_cancel₀ kernel_nonzero) (fun y _ i ↦ update_col_det_in_adjoin h_adjoin_top _ f y i) pred_trace

theorem etale_localization_away_discriminant (hfin : finite_generation_property_gaussian_theta_transformations g M) (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M) (f : Frame g M) :
    (aeval (fun i => algebraMap (generated_subalgebra_closure g M) (Localization.Away (frame_to_pair M f)) (element_to_pair M (f i))) :
      MvPolynomial (extended_domain_as_option g) ℚ →ₐ[ℚ] Localization.Away (frame_to_pair M f)).toRingHom.Etale := by
  by_cases h0 : frame_polynomial_gaussian_theta_transformations M f = 0
  · have ht : frame_to_pair M f = 0 := Subtype.ext h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (frame_to_pair M f))
      (frame_to_pair M f)
    have h1 : algebraMap (generated_subalgebra_closure g M) (Localization.Away (frame_to_pair M f)) (frame_to_pair M f) = 0 :=
      (congrArg (algebraMap (generated_subalgebra_closure g M) (Localization.Away (frame_to_pair M f))) ht).trans (map_zero _)
    rw [h1, isUnit_zero_iff] at hu
    have := subsingleton_of_zero_eq_one hu
    exact subsingleton_ring_hom_etale _
  obtain ⟨a, ha, het⟩ := etale_localization_exists_nonzero hfin pred_trace f h0
  exact etale_localization_away_unit_transfer ((IsUnit.mk0 a ha).map _) _ het

private theorem integral_elem_cleared_by_localization {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K)) {t : R} (ht : t ≠ 0)
    [IsIntegrallyClosed (Localization.Away t)] {p q : R}
    (hx : IsIntegral R (algebraMap R K p / algebraMap R K q)) :
    ∃ (k : ℕ) (c : R), algebraMap R K c = algebraMap R K p / algebraMap R K q * algebraMap R K t ^ k := by
  classical
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hunit : ∀ y : Submonoid.powers t, IsUnit (algebraMap R K y) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact IsUnit.mk0 _ (by rw [map_pow]; exact pow_ne_zero k ((map_ne_zero_iff _ hinj).mpr ht))
  let l : Localization.Away t →+* K := IsLocalization.lift hunit
  have hl : ∀ r, l (algebraMap R _ r) = algebraMap R K r := IsLocalization.lift_eq hunit
  have h_injective_30 : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).mpr fun z hz ↦ ?_
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) z
    change IsLocalization.mk' _ c s = z at hcs
    subst hcs
    have h := (IsLocalization.lift_mk'_spec hunit c 0 s).mp hz
    rw [mul_zero] at h
    have hc : c = 0 := hinj (by rw [h, map_zero])
    rw [hc, IsLocalization.mk'_zero]
  let : Algebra (Localization.Away t) K := l.toAlgebra
  have : IsScalarTower R (Localization.Away t) K := IsScalarTower.of_algebraMap_eq fun r ↦ (hl r).symm
  let L := IsFractionRing.liftAlgHom (R := Localization.Away t) (K := FractionRing (Localization.Away t))
    (g := Algebra.ofId (Localization.Away t) K) h_injective_30
  set x' : FractionRing (Localization.Away t) :=
    algebraMap _ _ (algebraMap R (Localization.Away t) p) / algebraMap _ _ (algebraMap R (Localization.Away t) q)
    with hx'
  have hL : ∀ z : Localization.Away t, L (algebraMap _ (FractionRing (Localization.Away t)) z) = l z :=
    fun z ↦ IsFractionRing.lift_algebraMap h_injective_30 z
  have l_x_prime_eq : L x' = algebraMap R K p / algebraMap R K q := by
    rw [hx', map_div₀, hL, hL]
    exact congrArg₂ (· / ·) (hl p) (hl q)
  have hxA : IsIntegral (Localization.Away t) (algebraMap R K p / algebraMap R K q) := hx.tower_top
  rw [← l_x_prime_eq] at hxA
  have h_is_integral_19 : IsIntegral (Localization.Away t) x' := (isIntegral_algHom_iff L L.toRingHom.injective).mp hxA
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (Localization.Away t))).mp h_is_integral_19
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
  change IsLocalization.mk' _ c s = y at hcs
  subst hcs
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨k, c, ?_⟩
  have hensel_lift_result : l (IsLocalization.mk' (Localization.Away t) c s) = algebraMap R K p / algebraMap R K q := by
    rw [← l_x_prime_eq, ← hy, hL]
  have h := (IsLocalization.lift_mk'_spec hunit c _ s).mp hensel_lift_result
  rw [← hk, map_pow] at h
  rw [h, mul_comm]

private theorem away_localization_integrally_closed (hfin : finite_generation_property_gaussian_theta_transformations g M) (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M)
    (f : Frame g M) (h0 : frame_polynomial_gaussian_theta_transformations M f ≠ 0) : IsIntegrallyClosed (Localization.Away (frame_to_pair M f)) := by
  have height_of_finite_family_nonneg : frame_to_pair M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have : IsDomain (Localization.Away (frame_to_pair M f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors height_of_finite_family_nonneg)
  let : Algebra (MvPolynomial (extended_domain_as_option g) ℚ) (Localization.Away (frame_to_pair M f)) :=
    (aeval (fun i ↦ algebraMap (generated_subalgebra_closure g M) (Localization.Away (frame_to_pair M f))
      (element_to_pair M (f i))) : MvPolynomial (extended_domain_as_option g) ℚ →ₐ[ℚ] _).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (extended_domain_as_option g) ℚ) (Localization.Away (frame_to_pair M f)) :=
    etale_localization_away_discriminant hfin pred_trace f
  exact bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.etale_algebra_integrally_closed_integrally_closed_instances (P := MvPolynomial (extended_domain_as_option g) ℚ)

private theorem element_is_fraction {x : fraction_ring_of_integral_domain g} (hx : x ∈ cyclotomic_subfield_closure g M) :
    ∃ p q : generated_subalgebra_closure g M, x = quotient_alg_hom_cyclotomic_quotient_ring_construction g M p / quotient_alg_hom_cyclotomic_quotient_ring_construction g M q := by
  rw [cyclotomic_subfield_closure, Subfield.mem_closure_iff] at hx
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  rw [← Subalgebra.coe_toSubring, Subring.closure_eq] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  exact ⟨⟨p', hp'⟩, ⟨q', hq'⟩, rfl⟩

private theorem integral_transitivity_gaussian_theta_transformations {x : fraction_ring_of_integral_domain g} (hxi : IsIntegral (cyclotomic_subalgebra_image g M) x) :
    IsIntegral (generated_subalgebra_closure g M) x := by
  let e : generated_subalgebra_closure g M ≃ₐ[ℚ] cyclotomic_subalgebra_image g M := Subalgebra.equivMapOfInjective (generated_subalgebra_closure g M)
    (IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)) (IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))
  have hcomp : (algebraMap (generated_subalgebra_closure g M) (fraction_ring_of_integral_domain g)).comp e.symm.toRingHom =
      (RingHom.id (fraction_ring_of_integral_domain g)).comp (algebraMap (cyclotomic_subalgebra_image g M) (fraction_ring_of_integral_domain g)) := by
    ext s
    exact congrArg Subtype.val (e.apply_symm_apply s)
  exact IsIntegral.map_of_comp_eq _ _ hcomp hxi

private theorem integral_element_cleared_by_frame_denominator (hfin : finite_generation_property_gaussian_theta_transformations g M) (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M)
    (f : Frame g M) {x : fraction_ring_of_integral_domain g} (hx : x ∈ cyclotomic_subfield_closure g M) (hxi : IsIntegral (cyclotomic_subalgebra_image g M) x) :
    ∃ k : ℕ, x * quotient_alg_hom_cyclotomic_quotient_ring_construction g M (frame_to_pair M f) ^ k ∈ cyclotomic_subalgebra_image g M := by
  by_cases h0 : frame_polynomial_gaussian_theta_transformations M f = 0
  · refine ⟨1, ?_⟩
    have h1 : quotient_alg_hom_cyclotomic_quotient_ring_construction g M (frame_to_pair M f) = 0 := by
      rw [alg_hom_to_localization_eq_algebra_map]
      exact (congrArg _ h0).trans (map_zero _)
    rw [h1, pow_one, mul_zero]
    exact zero_mem _
  have height_of_finite_family_nonneg : frame_to_pair M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have := away_localization_integrally_closed hfin pred_trace f h0
  obtain ⟨p, q, rfl⟩ := element_is_fraction hx
  obtain ⟨k, c, hc⟩ := integral_elem_cleared_by_localization (K := fraction_ring_of_integral_domain g) (quotient_alg_hom_injective g M) height_of_finite_family_nonneg
    (integral_transitivity_gaussian_theta_transformations hxi)
  refine ⟨k, ?_⟩
  have hc' : quotient_alg_hom_cyclotomic_quotient_ring_construction g M c = quotient_alg_hom_cyclotomic_quotient_ring_construction g M p / quotient_alg_hom_cyclotomic_quotient_ring_construction g M q * quotient_alg_hom_cyclotomic_quotient_ring_construction g M (frame_to_pair M f) ^ k := hc
  rw [← hc']
  exact quotient_hom_image_in_cyclotomic_image c

theorem integral_element_cleared_by_general_denominator (hfin : finite_generation_property_gaussian_theta_transformations g M) (pred_trace : transcendence_degree_bound_gaussian_theta_transformations_4 g M)
    (delta_bound_hypothesis : ideal_radical_nonvanishing g M) {n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ}
    (hn : ∀ σ, n σ ≠ 0 → parity_preserving_map σ) {x : fraction_ring_of_integral_domain g} (hx : x ∈ cyclotomic_subfield_closure g M)
    (hxi : IsIntegral (cyclotomic_subalgebra_image g M) x) :
    ∃ m : ℕ, x * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (weighted_sum_element_gaussian_theta_transformations M n) ^ m ∈ cyclotomic_subalgebra_image g M := by
  classical
  let J : Ideal (generated_subalgebra_closure g M) :=
    { carrier := {r | x * quotient_alg_hom_cyclotomic_quotient_ring_construction g M r ∈ cyclotomic_subalgebra_image g M}
      add_mem' := fun {a b} ha hb ↦ by
        change x * quotient_alg_hom_cyclotomic_quotient_ring_construction g M (a + b) ∈ cyclotomic_subalgebra_image g M
        rw [alg_hom_to_localization_map_add, mul_add]
        exact add_mem ha hb
      zero_mem' := by
        change x * quotient_alg_hom_cyclotomic_quotient_ring_construction g M 0 ∈ cyclotomic_subalgebra_image g M
        rw [alg_hom_to_localization_map_zero, mul_zero]
        exact zero_mem _
      smul_mem' := fun c r hr ↦ by
        change x * quotient_alg_hom_cyclotomic_quotient_ring_construction g M (c * r) ∈ cyclotomic_subalgebra_image g M
        rw [map_mul_is_mul, mul_left_comm]
        exact mul_mem (quotient_hom_image_in_cyclotomic_image c) hr }
  have hW : ∀ f, frame_to_pair M f ∈ J.radical := fun f ↦ by
    obtain ⟨k, hk⟩ := integral_element_cleared_by_frame_denominator hfin pred_trace f hx hxi
    refine ⟨k, ?_⟩
    change x * quotient_alg_hom_cyclotomic_quotient_ring_construction g M (frame_to_pair M f ^ k) ∈ cyclotomic_subalgebra_image g M
    rwa [alg_hom_to_localization_map_pow]
  have h_deformation : Ideal.span (Set.range fun f : Frame g M => frame_to_pair M f) ≤ J.radical :=
    Ideal.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hW f)
  have hT : ∀ σ, parity_preserving_map σ → product_over_parity_maps M σ ∈ J.radical := fun σ hσ ↦ by
    have h := Ideal.radical_mono h_deformation (delta_bound_hypothesis.1 σ hσ).1
    rwa [Ideal.radical_idem] at h
  have hsum : (⟨weighted_sum_element_gaussian_theta_transformations M n, weighted_sum_in_subalgebra M n⟩ : generated_subalgebra_closure g M) =
      ∑ σ, (n σ : generated_subalgebra_closure g M) * product_over_parity_maps M σ := by
    apply Subtype.ext
    simp [weighted_sum_element_gaussian_theta_transformations]
  have hch : (⟨weighted_sum_element_gaussian_theta_transformations M n, weighted_sum_in_subalgebra M n⟩ : generated_subalgebra_closure g M) ∈ J.radical := by
    rw [hsum]
    refine Ideal.sum_mem _ fun σ _ ↦ ?_
    by_cases h : n σ = 0
    · simp [h]
    · exact Ideal.mul_mem_left _ _ (hT σ (hn σ h))
  obtain ⟨m, hm⟩ := hch
  refine ⟨m, ?_⟩
  have h : x * quotient_alg_hom_cyclotomic_quotient_ring_construction g M (⟨weighted_sum_element_gaussian_theta_transformations M n, weighted_sum_in_subalgebra M n⟩ ^ m) ∈ cyclotomic_subalgebra_image g M := hm
  rwa [alg_hom_to_localization_map_pow] at h

end bounded_height_framework_2.gaussian_theta_transformations
