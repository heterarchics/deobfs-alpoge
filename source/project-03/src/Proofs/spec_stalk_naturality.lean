module
public import Proofs.dual_height_implication
public import Proofs.smooth_approximation_stalk
public import Proofs.formally_smooth_dedekind
public import Proofs.valuation_subring_uniqueness_2
public import Proofs.perfect_field_artinian_smooth

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems

namespace spec_stalk_naturality

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing smooth_frame_approximation_height_bounds smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : geometrically_integral_proper_over_spec L} (𝒩 : smooth_model_structure A R)

theorem from_spec_stalk_naturality (z : 𝒩.left) :
    𝒩.left.fromSpecStalk z ≫ 𝒩.hom = Spec.map (ring_to_stalk_map 𝒩 z) := by
  rw [← cancel_mono (Spec (.of R)).toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp]
  simp [ring_to_stalk_map]

theorem fromSpecStalk_ideal_computation (z : 𝒩.left) (p : PrimeSpectrum (𝒩.left.presheaf.stalk z)) :
    (𝒩.hom (𝒩.left.fromSpecStalk z p)).asIdeal = p.asIdeal.comap (ring_to_stalk_map 𝒩 z).hom := by
  show ((𝒩.left.fromSpecStalk z ≫ 𝒩.hom) p).asIdeal = _
  rw [from_spec_stalk_naturality]
  rfl

end spec_stalk_naturality

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing smooth_frame_approximation_height_bounds smooth_frame_approximation_height_bounds.smooth_approximation_stalk_maps
  spec_stalk_naturality

public theorem correlation_vanishing_implies_valuation_ring_existence_valuation_independence_main_theorems_2 : correlation_vanishing_implies_valuation_ring_existence_valuation_independence_main_theorems_3 := by
  intro _ K _ _ A 𝒩 w z hz hgen
  have h := left_converges 𝒩 (IsFractionRing.injective (𝓞 K) K) z
  let φ := (stalk_map_from_specialization 𝒩 h).hom
  have hinj : Function.Injective φ := stalk_map_injectivity_public K (𝓞 K) A 𝒩 z h
  have hc (r : 𝓞 K) : φ ((ring_to_stalk_map 𝒩 z).hom r) = algebraMap (𝓞 K) A.functionField_abelian_scheme_morphisms r := by
    rw [is_smooth_approximation_stalk_maps K (𝓞 K) A 𝒩 z h r, ← IsScalarTower.algebraMap_apply]
  let O : Subalgebra (𝓞 K) A.functionField_abelian_scheme_morphisms := { φ.range with algebraMap_mem' := fun c => ⟨_, hc c⟩ }
  have hmem (t : 𝒩.left.presheaf.stalk z) : φ t ∈ O := ⟨t, rfl⟩
  let g : 𝒩.left.presheaf.stalk z →+* O := φ.codRestrict O hmem
  have hg : Function.Bijective g :=
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
  let e : 𝒩.left.presheaf.stalk z ≃+* O := RingEquiv.ofBijective g hg
  have alg_elem_in_bot_over_alg_closed (r : 𝓞 K) : e ((ring_to_stalk_map 𝒩 z).hom r) = algebraMap (𝓞 K) O r := Subtype.ext (hc r)
  haveI : IsLocalRing O := .of_surjective' g hg.2
  letI := stalk_algebra_instance 𝒩 z
  obtain ⟨hE, formally_smooth_3⟩ := main_theorem_essentially_finite_and_formally_smooth K (𝓞 K) A 𝒩 z
  let eA : 𝒩.left.presheaf.stalk z ≃ₐ[𝓞 K] O := AlgEquiv.ofRingEquiv (f := e) alg_elem_in_bot_over_alg_closed
  haveI ess_finite_type : Algebra.EssFiniteType (𝓞 K) O := .of_surjective eA.toAlgHom eA.surjective
  haveI h_formally_smooth : Algebra.FormallySmooth (𝓞 K) O := .of_equiv eA
  have hmax : (maximalIdeal (𝒩.left.presheaf.stalk z)).comap (ring_to_stalk_map 𝒩 z).hom = w.asIdeal := by
    have := fromSpecStalk_ideal_computation 𝒩 z (closedPoint _)
    rw [Scheme.fromSpecStalk_closedPoint, hz] at this
    exact this.symm
  have h_w_bound_2 (r : 𝓞 K) (hr : r ∈ w.asIdeal) : algebraMap (𝓞 K) O r ∈ maximalIdeal O := by
    rw [← hmax, Ideal.mem_comap] at hr
    rw [← alg_elem_in_bot_over_alg_closed, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
    exact hr
  have kernel_nonzero : w.asIdeal.map (algebraMap (𝓞 K) O) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top (Ideal.map_le_iff_le_comap.mpr h_w_bound_2)
  have alg_map_injective_3 : Function.Injective (algebraMap (𝓞 K) A.functionField_abelian_scheme_morphisms) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K A.functionField_abelian_scheme_morphisms]
    exact (algebraMap K _).injective.comp (IsFractionRing.injective (𝓞 K) K)
  obtain ⟨P, hP, sup_tangent_det_pos, prime_lift⟩ := formally_smooth_valuation_extension.dedekind_prime_lifting_formally_smooth_valuation_extension_3 formally_smooth_valuation_extension.perfect_field_local_artinian_formally_smooth_is_field (𝓞 K) A.functionField_abelian_scheme_morphisms O
    w.asIdeal alg_map_injective_3 w.isMaximal w.ne_bot (Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot) h_formally_smooth ess_finite_type kernel_nonzero
  have p_eq_maximal_ideal : P = maximalIdeal O := by
    refine le_antisymm (le_maximalIdeal hP.ne_top) fun x hx => ?_
    obtain ⟨s, rfl⟩ := e.surjective x
    let p : PrimeSpectrum (𝒩.left.presheaf.stalk z) := ⟨P.comap (e : 𝒩.left.presheaf.stalk z →+* O), Ideal.comap_isPrime _ _⟩
    have hpz : 𝒩.left.fromSpecStalk z p ⤳ z := by
      have : 𝒩.left.fromSpecStalk z p ∈ Set.range (𝒩.left.fromSpecStalk z) := ⟨p, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at this
    have h_submodule_pow_le : 𝒩.hom (𝒩.left.fromSpecStalk z p) = 𝒩.hom z := by
      apply PrimeSpectrum.ext
      rw [fromSpecStalk_ideal_computation, hz, ← sup_tangent_det_pos, Ideal.comap_comap]
      congr 1
      exact RingHom.ext alg_elem_in_bot_over_alg_closed
    have hyz : 𝒩.left.fromSpecStalk z p = 𝒩.left.fromSpecStalk z (closedPoint _) :=
      (hgen _ hpz h_submodule_pow_le).trans Scheme.fromSpecStalk_closedPoint.symm
    have hp : P.comap (e : 𝒩.left.presheaf.stalk z →+* O) = maximalIdeal (𝒩.left.presheaf.stalk z) :=
      congrArg PrimeSpectrum.asIdeal ((𝒩.left.fromSpecStalk z).isEmbedding.injective hyz)
    have hs : s ∈ maximalIdeal (𝒩.left.presheaf.stalk z) := by
      rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff e]
      exact hx
    rw [← hp] at hs
    exact hs
  subst p_eq_maximal_ideal
  have h_tau_4 : (maximalIdeal O).primeCompl ≤ IsUnit.submonoid O := fun x hx => by
    simpa [IsUnit.mem_submonoid_iff, Ideal.primeCompl, mem_maximalIdeal, mem_nonunits_iff] using hx
  let eL : O ≃ₐ[O] Localization.AtPrime (maximalIdeal O) := IsLocalization.atUnits O _ h_tau_4
  haveI : ValuationRing O :=
    { cond' := fun a b => by
        obtain ⟨c, hc⟩ := PreValuationRing.cond' (eL a) (eL b)
        refine ⟨eL.symm c, ?_⟩
        rcases hc with hc | hc
        · left; apply eL.injective; simpa using hc
        · right; apply eL.injective; simpa using hc }
  haveI : IsFractionRing O A.functionField_abelian_scheme_morphisms := by
    refine (_root_.isLocalization_iff _ _).mpr ⟨?_, fun x => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · rintro ⟨y, hy⟩
      exact IsUnit.mk0 _ fun h0 => nonZeroDivisors.ne_zero hy (Subtype.ext h0)
    · obtain ⟨a, b, hb, hab⟩ := base_case_theorem K (𝓞 K) A 𝒩 z h x
      exact ⟨⟨g a, g b, mem_nonZeroDivisors_of_ne_zero fun h0 => hb (congrArg Subtype.val h0)⟩, hab⟩
    · rw [Subtype.ext hab]
  have complex_sign_to_zmod2 (x : A.functionField_abelian_scheme_morphisms) : x ∈ O ∨ x⁻¹ ∈ O := by
    rcases ValuationRing.isInteger_or_isInteger O x with ⟨y, hy⟩ | ⟨y, hy⟩
    · left; rw [← hy]; exact y.2
    · right; rw [← hy]; exact y.2
  let V : ValuationSubring K :=
    { O.toSubring.comap (algebraMap K A.functionField_abelian_scheme_morphisms) with
      mem_or_inv_mem' := fun c => by
        change algebraMap K A.functionField_abelian_scheme_morphisms c ∈ O ∨ algebraMap K A.functionField_abelian_scheme_morphisms c⁻¹ ∈ O
        rw [map_inv₀]
        exact complex_sign_to_zmod2 _ }
  have hV : ∀ c : K, c ∈ V ↔ w.valuation K c ≤ 1 := by
    refine formally_smooth_valuation_extension.valuation_subring_uniqueness_main K w V (fun r => ?_) fun r hr x hx hrx => ?_
    · change algebraMap K A.functionField_abelian_scheme_morphisms (algebraMap (𝓞 K) K r) ∈ O
      rw [← IsScalarTower.algebraMap_apply]
      exact O.algebraMap_mem r
    · have hx' : algebraMap K A.functionField_abelian_scheme_morphisms x ∈ O := hx
      refine h_w_bound_2 r hr (isUnit_iff_exists_inv.mpr ⟨⟨_, hx'⟩, Subtype.ext ?_⟩)
      change algebraMap (𝓞 K) A.functionField_abelian_scheme_morphisms r * algebraMap K A.functionField_abelian_scheme_morphisms x = 1
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K, ← map_mul,
        show algebraMap (𝓞 K) K r * x = 1 from hrx, map_one]
  refine ⟨O, ?_, ⟨complex_sign_to_zmod2, ess_finite_type, h_formally_smooth⟩, hV⟩
  rw [left_eq_range_hom 𝒩 h]
  rfl

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
