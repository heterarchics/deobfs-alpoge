import Proofs.elliptic_curve_dual_construction
import Proofs.trivial_dual_morphism
import Proofs.fg_subalgebra_separation
import Proofs.matrix_block_identity

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.Dual.dual_tensor_product

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField MonObj

variable {K : Type} [Field K]

theorem geometrically_integral_tensor_product (A B : Over (Spec (.of K))) [IsProper A.hom] [GeometricallyIntegral A.hom]
    [IsProper B.hom] [GeometricallyIntegral B.hom] : GeometricallyIntegral (A ⊗ B).hom := by
  change GeometricallyIntegral (pullback.fst A.hom B.hom ≫ A.hom)
  refine ⟨fun L _ x Z p q h => ?_⟩
  have : IsIntegral (pullback A.hom x) := GeometricallyIntegral.geometrically_isIntegral (f := A.hom) x
    (pullback.fst A.hom x) (pullback.snd A.hom x) (IsPullback.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback A.hom x) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.hom x)
  exact IsIntegral.of_isIso ((pullbackRightPullbackFstIso A.hom x (pullback.fst A.hom B.hom)).hom ≫ h.isoPullback.inv)

abbrev finset_prod_x (A B : geometrically_integral_proper_over_spec K) : geometrically_integral_proper_over_spec K where
  toOver := A.toOver ⊗ B.toOver
  grp := inferInstance
  proper := inferInstanceAs (IsProper (pullback.fst A.toOver.hom B.toOver.hom ≫ A.toOver.hom))
  integral := geometrically_integral_tensor_product _ _

def dual_tensor_eval_equiv (A B : geometrically_integral_proper_over_spec K) {R : Type} [CommRing R] (i : K →+* R) :
    (finset_prod_x A B).morphism_group i ≃+ A.morphism_group i × B.morphism_group i where
  toFun P := (Additive.ofMul (Additive.toMul P ≫ fst _ _), Additive.ofMul (Additive.toMul P ≫ snd _ _))
  invFun P := Additive.ofMul (lift (Additive.toMul P.1) (Additive.toMul P.2))
  left_inv P := congrArg Additive.ofMul (lift_comp_fst_snd (Additive.toMul P))
  right_inv P := Prod.ext (congrArg Additive.ofMul (lift_fst _ _)) (congrArg Additive.ofMul (lift_snd _ _))
  map_add' P Q := Prod.ext
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (fst _ _)))
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (snd _ _)))

private theorem nsmul_kernel_mul_prod {G H₁ H₂ : Type} [AddCommGroup G] [AddCommGroup H₁] [AddCommGroup H₂]
    (e : G ≃+ H₁ × H₂) (n : ℕ) : Nat.card (nsmulAddMonoidHom (α := G) n).ker =
      Nat.card (nsmulAddMonoidHom (α := H₁) n).ker * Nat.card (nsmulAddMonoidHom (α := H₂) n).ker := by
  have mem : ∀ {H : Type} [AddCommGroup H] (y : H), y ∈ (nsmulAddMonoidHom (α := H) n).ker ↔ n • y = 0 :=
    fun y => by rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  have key (x : G) : n • x = 0 ↔ n • e x = 0 := by rw [← map_nsmul, AddEquivClass.map_eq_zero_iff]
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x => (⟨(e x).1, (mem _).2 (congrArg Prod.fst ((key x).1 ((mem _).1 x.2)))⟩,
        ⟨(e x).2, (mem _).2 (congrArg Prod.snd ((key x).1 ((mem _).1 x.2)))⟩)
      invFun := fun y => ⟨e.symm (y.1.1, y.2.1), (mem _).2 ((key _).2 (by
        rw [AddEquiv.apply_symm_apply]
        exact Prod.ext ((mem _).1 y.1.2) ((mem _).1 y.2.2)))⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => by ext <;> simp }

private def to_integral_closure (A : geometrically_integral_proper_over_spec K) : galois_stabilizer_arithmetic.proper_integral_group_object_galois_stabilizer_arithmetic K := ⟨A.toOver, A.grp, A.proper, A.integral⟩

theorem dual_tensor_dim_additive {K : galois_stabilizer_spec.intermediate_field_Q_galois_stabilizer_arithmetic} (A B : geometrically_integral_proper_over_spec K) : (finset_prod_x A B).dim = A.dim + B.dim := by
  have T := kz_exponential_property.conclusion_implies_final vanishing_ideal_cone_geometry.summand_weight
  let i := algebraMap K (AlgebraicClosure ℚ)
  have hA : Nat.card (nsmulAddMonoidHom (α := A.morphism_group i) 2).ker = 2 ^ (2 * A.dim) :=
    T K (to_integral_closure A) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hB : Nat.card (nsmulAddMonoidHom (α := B.morphism_group i) 2).ker = 2 ^ (2 * B.dim) :=
    T K (to_integral_closure B) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hC : Nat.card (nsmulAddMonoidHom (α := (finset_prod_x A B).morphism_group i) 2).ker = 2 ^ (2 * (finset_prod_x A B).dim) :=
    T K (to_integral_closure (finset_prod_x A B)) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have e : 2 ^ (2 * (finset_prod_x A B).dim) = 2 ^ (2 * (A.dim + B.dim)) := by
    rw [← hC, nsmul_kernel_mul_prod (dual_tensor_eval_equiv A B i), hA, hB, ← pow_add, mul_add]
  have := Nat.pow_right_injective (le_refl 2) e
  omega

theorem dual_tensor_preserves_property [NumberField K] {A B : geometrically_integral_proper_over_spec K} (hA : abelian_variety_realizable A)
    (hB : abelian_variety_realizable B) : abelian_variety_realizable (finset_prod_x A B) := by
  obtain ⟨h_analytic_4, analytic_apply_shift⟩ := hA
  obtain ⟨hb_witness, pB⟩ := hB
  have := h_analytic_4.smooth
  have := hb_witness.smooth
  have := h_analytic_4.separated
  have := hb_witness.separated
  have := h_analytic_4.quasi_compact_hyp
  have := hb_witness.quasi_compact_hyp
  have h_spec_map_eq : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_analytic_4.build_monic_poly ≫ h_analytic_4.hom :=
    h_analytic_4.isPullback.w.symm
  have h_spec_map_eq_2 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = hb_witness.build_monic_poly ≫ hb_witness.hom :=
    hb_witness.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ hb_witness.build_monic_poly) (pullback.fst A.toOver.hom B.toOver.hom)
      hb_witness.hom (h_analytic_4.build_monic_poly ≫ h_analytic_4.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz hb_witness.isPullback
    rwa [h_spec_map_eq] at this
  have top : IsPullback (pullback.map _ _ _ _ h_analytic_4.build_monic_poly hb_witness.build_monic_poly _ h_spec_map_eq h_spec_map_eq_2)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst h_analytic_4.hom hb_witness.hom) h_analytic_4.build_monic_poly :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ h_analytic_4.build_monic_poly hb_witness.build_monic_poly _ h_spec_map_eq h_spec_map_eq_2 ≫ pullback.snd h_analytic_4.hom hb_witness.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ hb_witness.build_monic_poly from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback h_analytic_4.hom hb_witness.hom).flip
  exact ⟨{ left := pullback h_analytic_4.hom hb_witness.hom
           hom := pullback.fst h_analytic_4.hom hb_witness.hom ≫ h_analytic_4.hom
           smooth := inferInstance
           separated := inferInstance
           quasi_compact_hyp := inferInstance
           build_monic_poly := pullback.map _ _ _ _ h_analytic_4.build_monic_poly hb_witness.build_monic_poly _ h_spec_map_eq h_spec_map_eq_2
           isPullback := top.paste_vert h_analytic_4.isPullback }, inferInstanceAs (IsProper (pullback.fst h_analytic_4.hom hb_witness.hom ≫ h_analytic_4.hom))⟩

theorem trivial_dual_dim_zero : (smooth_frame_approximation_height_bounds.trivial_dual_over_field K).dim = 0 := by
  change ((topologicalKrullDim (PrimeSpectrum K)).unbotD 0).toNat = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  rfl

end dual_tensor_product

open CategoryTheory AlgebraicGeometry NumberField in
theorem dual_instance_dual_space_heights_3 : dual_tensor_product := fun K _ =>
  ⟨⟨smooth_frame_approximation_height_bounds.trivial_dual_over_field K, dual_tensor_product.trivial_dual_dim_zero, smooth_frame_approximation_height_bounds.trivial_dual_morphism K (𝓞 K),
    inferInstanceAs (IsProper (𝟙 (Spec (.of (𝓞 K)))))⟩,
    fun A B hA hB => ⟨dual_tensor_product.finset_prod_x A B, dual_tensor_product.dual_tensor_dim_additive A B, dual_tensor_product.dual_tensor_preserves_property hA hB⟩⟩

end bounded_height_framework.gaussian_theta_transformations.Dual
