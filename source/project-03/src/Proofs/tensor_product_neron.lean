module
public import Proofs.smooth_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.neron_model_factorization
open CategoryTheory AlgebraicGeometry NumberField TensorProduct

section Tensor
variable {R L B K : Type} [CommRing R] [Field L] [CommRing B] [Field K] [Algebra R L] [Algebra R B] [Algebra L K]

def tensor_product_map (ι : B →+* K) (hι : ∀ r, ι (algebraMap R B r) = algebraMap L K (algebraMap R L r)) :
    L ⊗[R] B →+* K :=
  letI : Algebra R K := ((algebraMap L K).comp (algebraMap R L)).toAlgebra
  (Algebra.TensorProduct.productMap
    ({ algebraMap L K with commutes' := fun _ => rfl } : L →ₐ[R] K)
    ({ ι with commutes' := hι } : B →ₐ[R] K)).toRingHom

private lemma tensor_product_map_tmul (ι : B →+* K) (hι) (c : L)
    (b : B) : tensor_product_map (L := L) ι hι (c ⊗ₜ[R] b) = algebraMap L K c * ι b := by
  simp [tensor_product_map]

private lemma tensor_product_map_injective_neron_model_factorization [IsFractionRing R L] (ι : B →+* K)
    (hι : ∀ r : R, ι (algebraMap R B r) = algebraMap L K (algebraMap R L r)) (hinj : Function.Injective ι) :
    Function.Injective (tensor_product_map (L := L) ι hι) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨m, b, rfl⟩ := localization_tensor_pure_tensor_form (R := L) (nonZeroDivisors R) t
  rw [tensor_product_map_tmul] at ht
  have hu : IsLocalization.mk' L (1 : R) m ≠ 0 := by
    intro h0
    have := IsLocalization.mk'_spec L (1 : R) m
    rw [h0, zero_mul] at this
    exact zero_ne_one (this.trans (map_one _))
  have hb : ι b = 0 := by
    rcases mul_eq_zero.mp ht with h | h
    · exact absurd ((map_eq_zero _).mp h) hu
    · exact h
  rw [(map_eq_zero_iff ι hinj).mp hb, TensorProduct.tmul_zero]

end Tensor

private lemma scheme_germ_presheaf_computation {L : Type} [Field L] (A : geometrically_integral_proper_over_spec L) (V : A.toOver.left.Opens)
    (hξ : genericPoint A.toOver.left ∈ V) (e) (c : Γ(Spec (.of L), ⊤)) :
    A.toOver.left.presheaf.germ V _ hξ (A.toOver.hom.appLE ⊤ V e c) =
      algebraMap L A.functionField_abelian_scheme_morphisms ((Scheme.ΓSpecIso (.of L)).hom c) := by
  show _ = A.toOver.left.germToFunctionField ⊤
    (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of L)).inv ((Scheme.ΓSpecIso (.of L)).hom c)))
  rw [Iso.hom_inv_id_apply, Scheme.Hom.appLE, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

public theorem smooth_implies_neron_factorization_public : smooth_implies_neron_factorization := by
  classical
  intro hC L R _ _ _ _ _ _ S _ A 𝒩 hN O hO hR hL
  obtain ⟨x₀⟩ := (inferInstance : Nonempty A.toOver.left)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    A.toOver.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
  haveI : Nonempty V := ⟨⟨x₀, hxV⟩⟩
  have hξ : genericPoint A.toOver.left ∈ V :=
    ((genericPoint_spec A.toOver.left).mem_open_set_iff V.isOpen).mpr ⟨x₀, trivial, hxV⟩
  have h_le_top : V ≤ A.toOver.hom ⁻¹ᵁ ⊤ := le_top
  have hft := A.toOver.hom.finiteType_appLE (isAffineOpen_top (Spec (.of L))) hV h_le_top
  letI := (A.toOver.hom.appLE ⊤ V h_le_top).hom.toAlgebra
  obtain ⟨s, hs⟩ := hft.out
  obtain ⟨B, _, _, ι, aeval_homogeneous_scaling_span_integrality_transcendence, hinj, hι, h_scaling_property, hF⟩ :=
    hC L R A.functionField_abelian_scheme_morphisms S O hO hR hL (s.image (A.toOver.left.germToFunctionField V))
  haveI : IsFractionRing R L := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (M := S) R L
  let ψ := tensor_product_map (L := L) ι hι
  have hψ : Function.Injective ψ := tensor_product_map_injective_neron_model_factorization ι hι hinj
  have hrange : ∀ t : Γ(A.toOver.left, V), A.toOver.left.presheaf.germ V _ hξ t ∈ ψ.range := by
    intro t
    have ht : t ∈ (⊤ : Subalgebra Γ(Spec (.of L), ⊤) Γ(A.toOver.left, V)) := trivial
    rw [← hs] at ht
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, hc, b, hb⟩ := hF _ (Finset.mem_image_of_mem _ hx)
      refine ⟨c⁻¹ ⊗ₜ[R] b, ?_⟩
      rw [tensor_product_map_tmul, ← hb, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    | algebraMap c =>
      refine ⟨(Scheme.ΓSpecIso (.of L)).hom c ⊗ₜ[R] 1, ?_⟩
      rw [tensor_product_map_tmul, map_one, mul_one]
      exact (scheme_germ_presheaf_computation A V hξ h_le_top c).symm
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun a b h => hψ (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let ρ : Γ(A.toOver.left, V) →+* L ⊗[R] B :=
    e.symm.toRingHom.comp ((A.toOver.left.presheaf.germ V _ hξ).hom.codRestrict ψ.range hrange)
  have hρ : ∀ t, ψ (ρ t) = A.toOver.left.presheaf.germ V _ hξ t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply _)
  let y := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hy : Smooth y := HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr aeval_homogeneous_scaling_span_integrality_transcendence)
  let j := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+* L ⊗[R] B))
  let y' := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : L →+* L ⊗[R] B))
  have hpb : IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R L B)).flip
  let φ := Spec.map (CommRingCat.ofHom ρ) ≫ hV.fromSpec
  have hφ : φ ≫ A.toOver.hom = y' := by
    have k := IsAffineOpen.SpecMap_appLE_fromSpec A.toOver.hom (isAffineOpen_top (Spec (.of L))) hV h_le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at k
    simp only [φ, Category.assoc]
    rw [← k, ← Spec.map_comp_assoc, ← Spec.map_comp]
    congr 1
    ext c
    apply hψ
    change ψ (ρ _) = ψ (c ⊗ₜ[R] 1)
    rw [hρ]
    exact (scheme_germ_presheaf_computation A V hξ h_le_top ((Scheme.ΓSpecIso (.of L)).inv c)).trans
      (by rw [tensor_product_map_tmul, map_one, mul_one]; simp)
  obtain ⟨f, ⟨-, hf⟩, -⟩ := hN (Spec (.of B)) (Spec (.of (L ⊗[R] B))) y y' j hy hpb φ hφ
  let ι' : B →+* O := ι.codRestrict O h_scaling_property
  refine ⟨Spec.map (CommRingCat.ofHom ι') ≫ f, ?_⟩
  have h1 : CommRingCat.ofHom ι' ≫ CommRingCat.ofHom O.val.toRingHom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+* L ⊗[R] B) ≫
        CommRingCat.ofHom ψ := by
    ext b
    change ι b = ψ (1 ⊗ₜ[R] b)
    rw [tensor_product_map_tmul, map_one, one_mul]
  have h2 : CommRingCat.ofHom ρ ≫ CommRingCat.ofHom ψ = A.toOver.left.presheaf.germ V _ hξ := by
    ext t
    exact hρ t
  rw [← Spec.map_comp_assoc, h1, Spec.map_comp, Category.assoc, hf,
    ← IsAffineOpen.fromSpecStalk_eq_fromSpecStalk hV hξ]
  simp only [φ, IsAffineOpen.fromSpecStalk, ← h2, Spec.map_comp, Category.assoc]

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds.neron_model_factorization
