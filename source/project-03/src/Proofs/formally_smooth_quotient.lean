module
public import Proofs.valuation_ring_subalgebra_ideal
public import Proofs.valuation_ring_smooth_ext
public import Proofs.perfect_field_artinian_smooth
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.DedekindDomain.Dvr

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.Dual.valuation_extension_kahler_2.formally_smooth_valuation

open NumberField IsDedekindDomain IsLocalRing
open scoped NNReal

private theorem formally_smooth_quotient_formally_smooth_valuation {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (Q : Ideal R) [Algebra.FormallySmooth R B] :
    Algebra.FormallySmooth (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.2 fun C _ _ J left_kernel_of_one_minus_eps g => ?_
  letI : Algebra R C := ((algebraMap (R ⧸ Q) C).comp (Ideal.Quotient.mk Q)).toAlgebra
  haveI : IsScalarTower R (R ⧸ Q) C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g' : B →ₐ[R] C ⧸ J :=
    (g.restrictScalars R).comp (Ideal.Quotient.mkₐ R (Q.map (algebraMap R B)))
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.comp_surjective R B J left_kernel_of_one_minus_eps g'
  have existence_of_differentiable_determinant_function : ∀ b ∈ Q.map (algebraMap R B), f b = 0 := by
    intro b hb
    refine Submodule.span_induction (hx := hb) ?_ (by simp) (fun x y _ _ hx hy => by
      rw [map_add, hx, hy, add_zero]) (fun a x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero])
    rintro _ ⟨q, hq, rfl⟩
    rw [f.commutes]
    change algebraMap (R ⧸ Q) C (Ideal.Quotient.mk Q q) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hq, map_zero]
  let alg_equiv_quotient : B ⧸ Q.map (algebraMap R B) →ₐ[R ⧸ Q] C :=
    { Ideal.Quotient.lift _ f.toRingHom existence_of_differentiable_determinant_function with
      commutes' := fun r => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
        change f (algebraMap R B r) = _
        rw [f.commutes]
        rfl }
  refine ⟨alg_equiv_quotient, AlgHom.ext fun x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact AlgHom.congr_fun hf b

set_option maxHeartbeats 1000000 in
theorem exists_uniformizer_in_dvr_comap {R F : Type} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    (A : Subalgebra R F) (Q : Ideal R) (hinj : Function.Injective (algebraMap R F)) (hQ : Q.IsMaximal)
    (h_log_height_nonneg_2 : Q ≠ ⊥) (hfin : Finite (R ⧸ Q)) [Algebra.FormallySmooth R A] [Algebra.EssFiniteType R A]
    (P : Ideal A) [hPp : P.IsPrime] (hQP : Q.map (algebraMap R A) ≤ P)
    (exists_orthogonal_nilpotent_element : ∀ P' : Ideal A, P'.IsPrime → Q.map (algebraMap R A) ≤ P' → P' ≤ P → P ≤ P') :
    ∃ r : R, algebraMap R A r ∈ P ∧ algebraMap R A r ≠ 0 ∧
      ∀ a : A, a ≠ 0 → ∃ (n : ℕ) (s t : A), s ∉ P ∧ t ∉ P ∧ a * s = algebraMap R A r ^ n * t := by
  classical
  haveI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  have hcomap : P.comap (algebraMap R A) = Q :=
    (hQ.eq_of_le (Ideal.IsPrime.comap (algebraMap R A)).ne_top
      (Ideal.map_le_iff_le_comap.1 hQP)).symm
  let B := Localization.AtPrime P
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B inferInstance
  haveI : IsDomain B := IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  haveI : Algebra.FormallySmooth A B := Algebra.FormallySmooth.of_isLocalization P.primeCompl
  haveI : Algebra.FormallySmooth R B := Algebra.FormallySmooth.comp R A B
  haveI : Algebra.EssFiniteType A B := Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
  haveI : Algebra.EssFiniteType R B := Algebra.EssFiniteType.comp R A B
  set I := Q.map (algebraMap R B) with hI
  have i_eq_map : I = (Q.map (algebraMap R A)).map (algebraMap A B) := by
    rw [hI, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hIm : I ≤ maximalIdeal B := by
    rw [i_eq_map, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hQP
  haveI : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal B).ne_top hIm)
  haveI : IsLocalRing (B ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  letI : Field (R ⧸ Q) := Ideal.Quotient.field Q
  haveI : Finite (R ⧸ Q) := hfin
  letI : Algebra (R ⧸ Q) (B ⧸ I) := Ideal.Quotient.algebraQuotientMapQuotient
  have bilinear_form_sub_left : Algebra.FormallySmooth (R ⧸ Q) (B ⧸ I) := formally_smooth_quotient_formally_smooth_valuation Q
  have transcendence_linear_dependence_from_unique_derivation : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ I) :=
    (inferInstance : Algebra.EssFiniteType (R ⧸ Q) (B ⧸ Q.map (algebraMap R B)))
  have hprime : ∀ p : Ideal (B ⧸ I), p.IsPrime → p.IsMaximal := by
    intro p hp
    let J := p.comap (Ideal.Quotient.mk I)
    have comap_eq_p : J.comap (algebraMap A B) = P := by
      refine le_antisymm ?_ (exists_orthogonal_nilpotent_element _ (Ideal.IsPrime.comap _) ?_ ?_)
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.under_maximalIdeal (I := P)).le
      · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        intro q hq
        change Ideal.Quotient.mk I (algebraMap R B q) ∈ p
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hq)]
        exact p.zero_mem
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.under_maximalIdeal (I := P)).le
    have left_kernel_of_one_minus_eps : J = maximalIdeal B := by
      rw [← IsLocalization.map_comap P.primeCompl B J]
      change Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) = _
      rw [comap_eq_p, Localization.AtPrime.map_eq_maximalIdeal]
    have pm_intertwining : p = maximalIdeal (B ⧸ I) := by
      refine le_antisymm (le_maximalIdeal hp.ne_top) fun x hx => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb : b ∈ maximalIdeal B := by
        by_contra h
        exact hx ((notMem_maximalIdeal.1 h).map _)
      rw [← left_kernel_of_one_minus_eps] at hb
      exact hb
    rw [pm_intertwining]
    exact maximalIdeal.isMaximal _
  haveI : Ring.KrullDimLE 0 (B ⧸ I) := Ring.krullDimLE_zero_iff.2 hprime
  haveI : IsArtinianRing (B ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have subfield_membership_2 : IsField (B ⧸ I) := smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension.perfect_field_local_artinian_formally_smooth_is_field (R ⧸ Q) (B ⧸ I) transcendence_linear_dependence_from_unique_derivation bilinear_form_sub_left
  have h_max_valuation_2 : I.IsMaximal := Ideal.Quotient.maximal_of_isField I subfield_membership_2
  have eq_maximal_ideal : I = maximalIdeal B := IsLocalRing.eq_maximalIdeal h_max_valuation_2
  haveI : Q.IsPrime := hQ.isPrime
  let rational_submodule_extension_property := Localization.AtPrime Q
  haveI : IsDiscreteValuationRing rational_submodule_extension_property :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R h_log_height_nonneg_2 rational_submodule_extension_property
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible rational_submodule_extension_property
  have hunit : ∀ y : Q.primeCompl, IsUnit (algebraMap R B y) := by
    rintro ⟨y, hy⟩
    change IsUnit (algebraMap R B y)
    rw [IsScalarTower.algebraMap_apply R A B]
    exact IsLocalization.map_units B (⟨algebraMap R A y, fun h => hy (by rw [← hcomap]; exact h)⟩ :
      P.primeCompl)
  let φ : rational_submodule_extension_property →+* B := IsLocalization.lift hunit
  have hφ : φ.comp (algebraMap R rational_submodule_extension_property) = algebraMap R B := IsLocalization.lift_comp hunit
  have h_maximal_ideal : maximalIdeal B = Ideal.span {φ ϖ} := by
    rw [← eq_maximal_ideal, hI, ← hφ, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
      Set.image_singleton]
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective Q.primeCompl ϖ
  change IsLocalization.mk' rational_submodule_extension_property r s = ϖ at hrs
  have transcendence_basis_implies_intermediate_field_generation : IsUnit (φ (algebraMap R rational_submodule_extension_property s)) := by
    rw [← RingHom.comp_apply, hφ]
    exact hunit s
  have hmax : maximalIdeal B = Ideal.span {algebraMap A B (algebraMap R A r)} := by
    rw [h_maximal_ideal, ← Ideal.span_singleton_mul_right_unit transcendence_basis_implies_intermediate_field_generation, ← map_mul, ← hrs, IsLocalization.mk'_spec,
      ← RingHom.comp_apply, hφ, IsScalarTower.algebraMap_apply R A B]
  have kernel_nonzero : maximalIdeal B ≠ ⊥ := by
    rw [← eq_maximal_ideal]
    obtain ⟨q, hq, zero_character_bounded_denominator⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_log_height_nonneg_2
    intro hbot
    have hmem : algebraMap R B q ∈ I := Ideal.mem_map_of_mem _ hq
    rw [hbot, Ideal.mem_bot, IsScalarTower.algebraMap_apply R A B] at hmem
    have h_poly_coeff_nonneg : algebraMap R A q = 0 :=
      IsLocalization.injective (M := P.primeCompl) (S := B) P.primeCompl_le_nonZeroDivisors
        (by rw [hmem, map_zero])
    have hF0 : algebraMap R F q = 0 := congrArg Subtype.val h_poly_coeff_nonneg
    exact zero_character_bounded_denominator (hinj (hF0.trans (map_zero _).symm))
  haveI : IsPrincipalIdealRing B :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := B)).out 5 1).1
      (show (maximalIdeal B).IsPrincipal from ⟨⟨_, hmax⟩⟩)
  haveI : IsDiscreteValuationRing B := ⟨kernel_nonzero⟩
  have hirr : Irreducible (algebraMap A B (algebraMap R A r)) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 hmax
  have h_last_13 : Function.Injective (algebraMap A B) :=
    IsLocalization.injective (M := P.primeCompl) (S := B) P.primeCompl_le_nonZeroDivisors
  refine ⟨r, ?_, fun h => hirr.ne_zero (by rw [h, map_zero]), fun a ha => ?_⟩
  · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff B P (algebraMap R A r)).1
      (by rw [hmax]; exact Ideal.mem_span_singleton_self _)
  have hb : algebraMap A B a ≠ 0 := fun h => ha (h_last_13 (by rw [h, map_zero]))
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hirr
  obtain ⟨⟨t, s⟩, height_one_spectrum_of_maximal⟩ := IsLocalization.surj P.primeCompl (u : B)
  have ht : t ∉ P := by
    have hu' : IsUnit (algebraMap A B t) := by
      rw [← height_one_spectrum_of_maximal]
      exact u.isUnit.mul (IsLocalization.map_units B s)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff B P t).1 hu'
  refine ⟨n, s, t, s.2, ht, h_last_13 ?_⟩
  rw [map_mul, map_mul, map_pow, hu, ← height_one_spectrum_of_maximal]
  ring

public theorem formally_smooth_dual_instance : formally_smooth_valuation := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ _ w w' O v aeval_homogeneous_scaling_span_integrality_transcendence valuation_char hcomp h_covering hO hL
  obtain ⟨bilinear_form_sub_left, hef, -⟩ := smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension.valuation_ring_extension_property_holds_formally_smooth_valuation_extension L K L' K' w w' O aeval_homogeneous_scaling_span_integrality_transcendence.2.2 aeval_homogeneous_scaling_span_integrality_transcendence.2.1 valuation_char hcomp h_covering
  haveI := bilinear_form_sub_left
  haveI := hef
  have hA1 : ∀ a ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), v a ≤ 1 :=
    fun a ha => valuation_bounded_on_adjoin_image hO hL ha
  obtain ⟨P, hPp, hP⟩ := prime_ideal_from_valuation_subalgebra _ hA1
  have hwP : w'.asIdeal.map (algebraMap (𝓞 L') (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O))) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    exact (hP _).2 (valuation_strict_on_small_elements hL ((w'.valuation_lt_one_iff_mem (K := L') c).2 hc))
  haveI : Finite (𝓞 L' ⧸ w'.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot w'.asIdeal w'.ne_bot
  obtain ⟨r, h_aeval_in_p_2, hr0, hfac⟩ := exists_uniformizer_in_dvr_comap (Algebra.adjoin (𝓞 L') (algebraMap K K' '' O)) w'.asIdeal
    ((algebraMap L' K').injective.comp (IsFractionRing.injective (𝓞 L') L')) w'.isMaximal w'.ne_bot
    inferInstance P hwP (fun P' hP' hw hle => valuation_ideal_equality (hP' := hP') valuation_char hcomp.1 h_covering hO P hP P' hw hle)
  have hv1 : ∀ a : Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), a ∉ P → v (a : K') = 1 :=
    fun a ha => le_antisymm (hA1 _ a.2) (not_lt.1 fun h => ha ((hP a).2 h))
  have coord_i_le_k_sq : v (algebraMap (𝓞 L') K' r) < 1 := (hP _).1 h_aeval_in_p_2
  have r_nonneg : algebraMap (𝓞 L') K' r ≠ 0 := fun h => hr0 (Subtype.ext h)
  have val_alg_map_ne_zero : v (algebraMap (𝓞 L') K' r) ≠ 0 := (Valuation.ne_zero_iff v).2 r_nonneg
  have h_adjoin_divisibility : ∀ y ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O), y ≠ 0 → ∃ (n : ℕ) (s t : K'),
      s ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O) ∧ t ∈ Algebra.adjoin (𝓞 L') (algebraMap K K' '' O) ∧
      v s = 1 ∧ v t = 1 ∧ y * s = algebraMap (𝓞 L') K' r ^ n * t ∧ v y = v (algebraMap (𝓞 L') K' r) ^ n := by
    intro y hy hy0
    obtain ⟨n, s, t, hs, ht, e⟩ := hfac ⟨y, hy⟩ (fun h => hy0 (congrArg Subtype.val h))
    have e' : y * s = algebraMap (𝓞 L') K' r ^ n * t := congrArg Subtype.val e
    refine ⟨n, s, t, s.2, t.2, hv1 s hs, hv1 t ht, e', ?_⟩
    have boolean_component_weight := congrArg v e'
    rwa [map_mul, map_mul, map_pow, hv1 s hs, hv1 t ht, mul_one, mul_one] at boolean_component_weight
  refine ⟨r, coord_i_le_k_sq, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, t, ht, height_of_finite_family_nonneg, hxt⟩ := exists_integral_clearenominator aeval_homogeneous_scaling_span_integrality_transcendence.1 hcomp.2.2 x
    have hy0 : y ≠ 0 := by rw [← hxt]; exact mul_ne_zero hx height_of_finite_family_nonneg
    obtain ⟨n, -, -, -, -, -, -, -, hvy⟩ := h_adjoin_divisibility y hy hy0
    obtain ⟨m, -, -, -, -, -, -, -, hvt⟩ := h_adjoin_divisibility t ht height_of_finite_family_nonneg
    have h_v_ne_zero : v t ≠ 0 := (Valuation.ne_zero_iff v).2 height_of_finite_family_nonneg
    refine ⟨(n : ℤ) - m, ?_⟩
    show v x = v (algebraMap (𝓞 L') K' r) ^ ((n : ℤ) - m)
    rw [zpow_sub₀ val_alg_map_ne_zero, zpow_natCast, zpow_natCast, ← hvy, ← hvt, ← hxt, map_mul,
      mul_div_cancel_right₀ _ h_v_ne_zero]
  · obtain ⟨y, hy, t, ht, height_of_finite_family_nonneg, hxt⟩ := exists_integral_clearenominator aeval_homogeneous_scaling_span_integrality_transcendence.1 hcomp.2.2 x
    by_cases hx0 : x = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, map_one v, by rw [hx0, zero_mul]⟩
    have hy0 : y ≠ 0 := by rw [← hxt]; exact mul_ne_zero hx0 height_of_finite_family_nonneg
    obtain ⟨n, s₁, t₁, hs₁, ht₁, n_s_t_existence, h_coeff_bound_9, e₁, hvy⟩ := h_adjoin_divisibility y hy hy0
    obtain ⟨m, s₂, t₂, hs₂, ht₂, h_family_bound, h_height_bound_37, e₂, hvt⟩ := h_adjoin_divisibility t ht height_of_finite_family_nonneg
    have hmn : m ≤ n := by
      have h : v y ≤ v t := by
        rw [← hxt, map_mul]
        exact mul_le_of_le_one_left' hx
      rw [hvy, hvt] at h
      exact (pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.2 val_alg_map_ne_zero) coord_i_le_k_sq).1 h
    refine ⟨algebraMap (𝓞 L') K' r ^ (n - m) * (t₁ * s₂),
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ r) _)
        (Subalgebra.mul_mem _ ht₁ hs₂),
      s₁ * t₂, Subalgebra.mul_mem _ hs₁ ht₂, by rw [map_mul, n_s_t_existence, h_height_bound_37, mul_one], ?_⟩
    refine mul_left_cancel₀ (pow_ne_zero m r_nonneg) ?_
    calc algebraMap (𝓞 L') K' r ^ m * (x * (s₁ * t₂))
        = x * s₁ * (algebraMap (𝓞 L') K' r ^ m * t₂) := by ring
      _ = x * t * s₁ * s₂ := by rw [← e₂]; ring
      _ = algebraMap (𝓞 L') K' r ^ n * t₁ * s₂ := by rw [hxt, e₁]
      _ = algebraMap (𝓞 L') K' r ^ m * (algebraMap (𝓞 L') K' r ^ (n - m) * (t₁ * s₂)) := by
        rw [show algebraMap (𝓞 L') K' r ^ n = algebraMap (𝓞 L') K' r ^ m * algebraMap (𝓞 L') K' r ^ (n - m) by
          rw [← pow_add, Nat.add_sub_cancel' hmn]]
        ring

end bounded_height_framework.gaussian_theta_transformations.Dual.valuation_extension_kahler_2.formally_smooth_valuation
