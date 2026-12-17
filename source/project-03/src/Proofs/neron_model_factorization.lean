module
public import Proofs.smooth_adelic_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.neron_model_factorization
open CategoryTheory AlgebraicGeometry NumberField

def local_ring_factorization_through_neron_model : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : geometrically_integral_proper_over_spec L)
  (𝒩 : smooth_model_structure A R) (O : Type) [CommRing O] [IsLocalRing O] (ι : O →+* A.functionField_abelian_scheme_morphisms)
  (h : Spec (.of O) ⟶ 𝒩.left), Spec.map (CommRingCat.ofHom ι) ≫ h =
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.build_monic_poly → ∃ z, 𝒩.germ_image_set z ⊆ Set.range ι

def valuation_subring_spec_map_exists_neron_model_factorization_2 : Prop := ∀ (L : Type) [Field L] (A : geometrically_integral_proper_over_spec L) (O : ValuationSubring A.functionField_abelian_scheme_morphisms),
  (∀ c : L, algebraMap L A.functionField_abelian_scheme_morphisms c ∈ O) → ∃ h : Spec (.of O) ⟶ A.toOver.left,
    Spec.map (CommRingCat.ofHom O.subtype) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _)

def smooth_approximation_property_neron_model_factorization_2 : Prop := ∀ (L R K : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R]
  [Algebra R L] [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] [Field K] [Algebra L K]
  (O : Subalgebra (𝓞 L) K), is_adic_ring_condition L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
  (∃ c : L, algebraMap L K c ∉ O) → ∀ F : Finset K,
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (ι : B →+* K), Algebra.Smooth R B ∧ Function.Injective ι ∧
    (∀ r : R, ι (algebraMap R B r) = algebraMap L K (algebraMap R L r)) ∧ (∀ b, ι b ∈ O) ∧
    ∀ x ∈ F, ∃ c : L, c ≠ 0 ∧ ∃ b, algebraMap L K c * x = ι b

def neron_model_spec_factorization : Prop := ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L]
  [IsScalarTower (𝓞 L) R L] (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : geometrically_integral_proper_over_spec L)
  (𝒩 : smooth_model_structure A R), 𝒩.unique_extension_property_neron_model_extension_sets → ∀ O : Subalgebra (𝓞 L) A.functionField_abelian_scheme_morphisms, is_adic_ring_condition L O →
    (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → (∃ c : L, algebraMap L A.functionField_abelian_scheme_morphisms c ∉ O) →
    ∃ h : Spec (.of O) ⟶ 𝒩.left,
      Spec.map (CommRingCat.ofHom O.val.toRingHom) ≫ h = A.toOver.left.fromSpecStalk (genericPoint _) ≫ 𝒩.build_monic_poly

def smooth_implies_neron_factorization : Prop := smooth_approximation_property_neron_model_factorization_2 → neron_model_spec_factorization

theorem subalgebra_is_local_ring {L K : Type} [Field L] [Field K] [Algebra L K] {O : Subalgebra (𝓞 L) K}
    (hO : is_adic_ring_condition L O) : IsLocalRing O :=
  inferInstanceAs (IsLocalRing ({ O.toSubring with mem_or_inv_mem' := hO.1 } : ValuationSubring K))

theorem main_result_internal (hc : local_ring_factorization_through_neron_model) (hk : valuation_subring_spec_map_exists_neron_model_factorization_2) (boolean_component_weight : neron_model_spec_factorization) : smooth_frame_approximation_height_bounds.neron_model_factorization := by
  intro L R _ _ _ _ _ _ S _ A 𝒩 hN O hO hR
  by_cases hL : ∀ c : L, algebraMap L A.functionField_abelian_scheme_morphisms c ∈ O
  · let O' : ValuationSubring A.functionField_abelian_scheme_morphisms := { O.toSubring with mem_or_inv_mem' := hO.1 }
    obtain ⟨h, hh⟩ := hk L A O' hL
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O' O'.subtype (h ≫ 𝒩.build_monic_poly) (by rw [← Category.assoc, hh])
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩
  · push_neg at hL
    obtain ⟨h, hh⟩ := boolean_component_weight L R S A 𝒩 hN O hO hR hL
    haveI := subalgebra_is_local_ring hO
    obtain ⟨z, hz⟩ := hc L R A 𝒩 O O.val.toRingHom h hh
    exact ⟨z, hz.trans (by rintro _ ⟨y, rfl⟩; exact y.2)⟩

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.neron_model_factorization
