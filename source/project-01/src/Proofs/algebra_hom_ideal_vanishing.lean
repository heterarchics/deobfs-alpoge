module
public import Proofs.integral_criterion_algebra_homs

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open PrimeSpectrum

private theorem exists_algebra_hom_vanishing_on_ideal {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] {I : Ideal R} (hI : I ≠ ⊤) :
    ∃ x : R →ₐ[ℂ] ℂ, ∀ a ∈ I, x a = 0 := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType ℂ (R ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ M)
      (Ideal.Quotient.mkₐ_surjective ℂ M)
  have : Module.Finite ℂ (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ M)
  have hbij : Function.Bijective (algebraMap ℂ (R ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : ℂ ≃ₐ[ℂ] R ⧸ M := AlgEquiv.ofBijective (Algebra.ofId ℂ (R ⧸ M)) hbij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M), fun a ha => ?_⟩
  have : Ideal.Quotient.mk M a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIM ha)
  simp [Ideal.Quotient.mkₐ_eq_mk, this]

theorem injective_alg_hom_nonvanishing_lift_main : injective_alg_hom_nonvanishing_lift := by
  intro B A _ _ _ _ _ _ _ _ ι hι h hh
  let poly_map_def := Localization.Away h
  have house_pow_le_pow_house : Submonoid.powers h ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh
  have : IsDomain poly_map_def := IsLocalization.isDomain_localization house_pow_le_pow_house
  have h_alg_map_injective : Function.Injective (algebraMap A poly_map_def) := IsLocalization.injective poly_map_def house_pow_le_pow_house
  let f : B →+* poly_map_def := (algebraMap A poly_map_def).comp (ι : B →+* A)
  have hf_inj : Function.Injective f := h_alg_map_injective.comp hι
  have hcomp : f.comp (algebraMap ℂ B) = algebraMap ℂ poly_map_def := by
    ext c
    simp [f, IsScalarTower.algebraMap_apply ℂ A poly_map_def]
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  have hft : f.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ B)
    rw [hcomp, RingHom.finiteType_algebraMap]
    infer_instance
  have hfp : f.FinitePresentation := RingHom.FinitePresentation.of_finiteType.mp hft
  obtain ⟨S, hS⟩ := exists_constructibleSetData_iff.mpr (isConstructible_range_comap hfp)
  let gen : PrimeSpectrum B := ⟨⊥, Ideal.isPrime_bot⟩
  have hgen : gen ∈ Set.range (comap f) := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    ext b
    simp only [comap_asIdeal, Ideal.mem_comap, Ideal.mem_bot, gen]
    exact ⟨fun hb => hf_inj (by rw [hb, map_zero]), fun hb => by rw [hb, map_zero]⟩
  rw [← hS] at hgen
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion] at hgen
  obtain ⟨C, hCS, hC⟩ := hgen
  simp only [BasicConstructibleSetData.toSet, Set.mem_sdiff, mem_zeroLocus,
    Set.singleton_subset_iff, SetLike.mem_coe] at hC
  obtain ⟨strong_kernel_prop, hCf⟩ := hC
  refine ⟨C.f, fun h0 => hCf (by simp [gen, h0]), fun y hy => ?_⟩
  let p : PrimeSpectrum B := ⟨RingHom.ker y, RingHom.ker_isPrime _⟩
  have hp : p ∈ Set.range (comap f) := by
    rw [← hS]
    simp only [ConstructibleSetData.toSet, Set.mem_iUnion]
    refine ⟨C, hCS, ?_⟩
    simp only [BasicConstructibleSetData.toSet, Set.mem_sdiff, mem_zeroLocus,
      Set.singleton_subset_iff, SetLike.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      have hi : C.g i = 0 := by simpa [gen] using strong_kernel_prop ⟨i, rfl⟩
      simp [p, hi]
    · simpa [p, RingHom.mem_ker] using hy
  obtain ⟨P, hP⟩ := hp
  have hle : (RingHom.ker y).map f ≤ P.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    have hb' : b ∈ (comap f P).asIdeal := by rw [hP]; exact hb
    simpa using hb'
  have kernel_nonzero : (RingHom.ker y).map f ≠ ⊤ := fun htop =>
    P.isPrime.ne_top (top_le_iff.mp (htop ▸ hle))
  obtain ⟨x', hx'⟩ := exists_algebra_hom_vanishing_on_ideal kernel_nonzero
  refine ⟨x'.comp (IsScalarTower.toAlgHom ℂ A poly_map_def), ?_, ?_⟩
  · have hu : IsUnit (algebraMap A poly_map_def h) := IsLocalization.Away.algebraMap_isUnit h
    simpa using (hu.map x').ne_zero
  · ext b
    have hmem : b - algebraMap ℂ B (y b) ∈ RingHom.ker y := by simp [RingHom.mem_ker]
    have h1 := hx' _ (Ideal.mem_map_of_mem f hmem)
    have h2 : f (algebraMap ℂ B (y b)) = algebraMap ℂ poly_map_def (y b) := by rw [← hcomp]; rfl
    rw [map_sub, h2, map_sub, AlgHom.commutes] at h1
    simpa [f, sub_eq_zero] using h1

end bounded_height_framework_2.gaussian_theta_transformations
