module
public import Proofs.valuation_ring_lifting
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.DedekindDomain.Dvr

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension

open IsLocalRing

private lemma formally_smooth_quotient_formally_smooth_valuation {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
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
theorem dedekind_prime_lifting_formally_smooth_valuation_extension_3 : dedekind_prime_lifting_formally_smooth_valuation_extension_2 := by
  intro h_intro_2 R F _ _ _ _ A Q _ hQ h_log_height_nonneg_2 hfin eval_homogeneous_scaling_integral_nullstellensatz implicit_function_derivative_identity_homogeneous_poly_estimates bounded_section_degree
  classical
  haveI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  obtain ⟨M, hM, le_maximal⟩ := Ideal.exists_le_maximal _ bounded_section_degree
  haveI := hM.isPrime
  obtain ⟨P, h_min_prime, -⟩ := Ideal.exists_minimalPrimes_le le_maximal
  haveI hPp : P.IsPrime := h_min_prime.1.1
  have hQP : Q.map (algebraMap R A) ≤ P := h_min_prime.1.2
  have hcomap : P.comap (algebraMap R A) = Q :=
    (hQ.eq_of_le (Ideal.IsPrime.comap (algebraMap R A)).ne_top
      (Ideal.map_le_iff_le_comap.1 hQP)).symm
  refine ⟨P, hPp, hcomap, ?_⟩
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
      refine le_antisymm ?_ (h_min_prime.2 ⟨Ideal.IsPrime.comap _, ?_⟩ ?_)
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.comap_maximalIdeal (I := P)).le
      · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
        intro q hq
        change Ideal.Quotient.mk I (algebraMap R B q) ∈ p
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hq)]
        exact p.zero_mem
      · exact (Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.comap _).ne_top)).trans
          (Localization.AtPrime.comap_maximalIdeal (I := P)).le
    have left_kernel_of_one_minus_eps : J = maximalIdeal B := by
      rw [← IsLocalization.map_comap P.primeCompl B J]
      change Ideal.map (algebraMap A B) (J.comap (algebraMap A B)) = _
      rw [comap_eq_p, Localization.AtPrime.map_eq_maximalIdeal]
    have pm_intertwining_2 : p = maximalIdeal (B ⧸ I) := by
      refine le_antisymm (le_maximalIdeal hp.ne_top) fun x hx => ?_
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hb : b ∈ maximalIdeal B := by
        by_contra h
        exact hx ((notMem_maximalIdeal.1 h).map _)
      rw [← left_kernel_of_one_minus_eps] at hb
      exact hb
    rw [pm_intertwining_2]
    exact maximalIdeal.isMaximal _
  haveI : Ring.KrullDimLE 0 (B ⧸ I) := Ring.krullDimLE_zero_iff.2 hprime
  haveI : IsArtinianRing (B ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have subfield_membership_2 : IsField (B ⧸ I) := h_intro_2 (R ⧸ Q) (B ⧸ I) transcendence_linear_dependence_from_unique_derivation bilinear_form_sub_left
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
  have hprinc : (maximalIdeal B).IsPrincipal := by
    refine ⟨⟨φ ϖ, ?_⟩⟩
    rw [← eq_maximal_ideal, hI, ← hφ, ← Ideal.map_map, Localization.AtPrime.map_eq_maximalIdeal,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.map_span,
      Set.image_singleton]
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := B)).out 5 2).1 hprinc

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.formally_smooth_valuation_extension
