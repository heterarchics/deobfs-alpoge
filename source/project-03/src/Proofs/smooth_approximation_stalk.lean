module
public import Proofs.smooth_approx_stalk_maps
public import Proofs.base_fraction_decomposition
public import Proofs.stalk_map_injectivity
public import Proofs.formally_smooth_stalk

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds

namespace smooth_approximation_stalk_maps

open CategoryTheory AlgebraicGeometry Limits NumberField

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : geometrically_integral_proper_over_spec L} (𝒩 : smooth_model_structure A R)

theorem left_converges [IsDomain R] (hr_applied : Function.Injective (algebraMap R L)) (z : 𝒩.left) :
    generic_point_specialization 𝒩 ⤳ z := by
  have : Smooth 𝒩.hom := 𝒩.smooth
  have hbot : (⊥ : PrimeSpectrum R) ⤳ 𝒩.hom z := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨z', h_generalizing, hz'⟩ := Flat.generalizingMap 𝒩.hom hbot
  let η : Spec (.of L) := (⊥ : PrimeSpectrum L)
  have hη : Spec.map (CommRingCat.ofHom (algebraMap R L)) η = 𝒩.hom z' := by
    rw [hz']
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ hr_applied
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z' η hη.symm
  let e := 𝒩.isPullback.isoPullback
  have hy : 𝒩.build_monic_poly (e.inv w) = z' := by
    rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hw]
  rw [← hy] at h_generalizing
  exact ((genericPoint_specializes (e.inv w)).map 𝒩.build_monic_poly.continuous).trans h_generalizing

theorem left_eq_range_hom {z : 𝒩.left} (h : generic_point_specialization 𝒩 ⤳ z) :
    𝒩.germ_image_set z = Set.range (stalk_map_from_specialization 𝒩 h).hom := by
  ext x
  constructor
  · rintro ⟨U, hz, kernel_nonzero, s, rfl⟩
    exact ⟨_, germ_compatibility_under_morphism 𝒩 h U hz s⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨U, hz, s, rfl⟩ := TopCat.Presheaf.germ_exist _ t
    exact ⟨U, hz, ⟨⟨genericPoint _, h.mem_open U.isOpen hz⟩⟩, s, germ_compatibility_under_morphism 𝒩 h U hz s⟩

theorem main_result_internal (hI : injectivity_of_stalk_map) (hF : germ_units) (hS : essentially_finite_and_formally_smooth) (hC : stalk_map_compatibility) :
    smooth_approximation_stalk_maps := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 z
  have : Nontrivial R := (algebraMap R L).domain_nontrivial
  have h0 : (0 : 𝓞 L) ∉ S := fun h =>
    not_isUnit_zero (M₀ := R) (by simpa using IsLocalization.map_units R (⟨0, h⟩ : S))
  have hS0 : S ≤ nonZeroDivisors (𝓞 L) := le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R hS0
  have : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S R L
  have h := left_converges 𝒩 (IsFractionRing.injective R L) z
  let φ := (stalk_map_from_specialization 𝒩 h).hom
  have hc (r : R) : φ ((ring_to_stalk_map 𝒩 z).hom r) = algebraMap L A.functionField_abelian_scheme_morphisms (algebraMap R L r) :=
    hC L R A 𝒩 z h r
  have c_choice_2 (c : 𝓞 L) :
      φ ((ring_to_stalk_map 𝒩 z).hom (algebraMap (𝓞 L) R c)) = algebraMap (𝓞 L) A.functionField_abelian_scheme_morphisms c := by
    rw [hc, ← IsScalarTower.algebraMap_apply (𝓞 L) R L, ← IsScalarTower.algebraMap_apply (𝓞 L) L]
  let O : Subalgebra (𝓞 L) A.functionField_abelian_scheme_morphisms :=
    { φ.range with algebraMap_mem' := fun c => ⟨_, c_choice_2 c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hI L R A 𝒩 z h (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  letI := stalk_algebra_instance 𝒩 z
  letI : Algebra (𝓞 L) (𝒩.left.presheaf.stalk z) :=
    ((algebraMap R (𝒩.left.presheaf.stalk z)).comp (algebraMap (𝓞 L) R)).toAlgebra
  haveI : IsScalarTower (𝓞 L) R (𝒩.left.presheaf.stalk z) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hE, formally_smooth_3⟩ := hS L R A 𝒩 z
  haveI : Algebra.EssFiniteType (𝓞 L) R := .of_isLocalization R S
  haveI : Algebra.FormallySmooth (𝓞 L) R := .of_isLocalization S
  haveI := Algebra.EssFiniteType.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  haveI := Algebra.FormallySmooth.comp (𝓞 L) R (𝒩.left.presheaf.stalk z)
  let e : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 L] O :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective g hg) fun c => Subtype.ext (c_choice_2 c)
  refine ⟨O, ⟨IsLocalRing.of_surjective' g hg.2, ?_, .of_surjective e.toAlgHom e.surjective, .of_equiv e⟩,
    ?_, fun r => ⟨_, hc r⟩⟩
  · refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := hF L R A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  · rw [left_eq_range_hom 𝒩 h]
    rfl

end smooth_approximation_stalk_maps

public theorem main_theorem_public : smooth_approximation_stalk_maps :=
  smooth_approximation_stalk_maps.main_result_internal smooth_approximation_stalk_maps.stalk_map_injectivity_public smooth_approximation_stalk_maps.base_case_theorem
    smooth_approximation_stalk_maps.main_theorem_essentially_finite_and_formally_smooth smooth_approximation_stalk_maps.is_smooth_approximation_stalk_maps

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
