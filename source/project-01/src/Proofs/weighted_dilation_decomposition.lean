module
public import Proofs.integral_closure_weighted

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

open MvPolynomial DirectSum IsLocalization

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {σ : Type} (w : σ → ℕ)

private noncomputable def weighted_dilation_alg_hom (c : ℚ) : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial σ ℚ :=
  (toAlgebra ℚ (fun m ↦ weightedHomogeneousSubmodule ℚ w m)
    (fun m ↦ c ^ m • (weightedHomogeneousSubmodule ℚ w m).subtype)
    (by simp [SetLike.coe_gOne])
    (fun a b ↦ by
      simp only [LinearMap.smul_apply, Submodule.subtype_apply, SetLike.coe_gMul, pow_add]
      rw [smul_mul_smul_comm])).comp
    (decomposeAlgEquiv (weightedHomogeneousSubmodule ℚ w)).toAlgHom

private lemma weighted_dilation_on_homogeneous (c : ℚ) {m : ℕ} {P : MvPolynomial σ ℚ}
    (hP : P.IsWeightedHomogeneous w m) : weighted_dilation_alg_hom w c P = c ^ m • P := by
  have hmem : P ∈ weightedHomogeneousSubmodule ℚ w m := hP
  simp only [weighted_dilation_alg_hom, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    decomposeAlgEquiv_apply, decompose_of_mem _ hmem, toAlgebra_apply]
  exact toSemiring_of
    (fun i ↦ (c ^ i • (weightedHomogeneousSubmodule ℚ w i).subtype).toAddMonoidHom) _ _ m _

private lemma weighted_homogeneous_decomposition_integral_closure_weighted_homogeneous (P : MvPolynomial σ ℚ) :
    ∑ m ∈ P.support.image (Finsupp.weight w), weightedHomogeneousComponent w m P = P := by
  classical
  conv_rhs => rw [← sum_weightedHomogeneousComponent w P]
  refine (finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_).symm
  by_contra h
  refine hm (weightedHomogeneousComponent_eq_zero' m P fun d hd hdm ↦ h ?_)
  exact Finset.mem_image.2 ⟨d, hd, hdm⟩

private lemma weighted_dilation_expansion (c : ℚ) (P : MvPolynomial σ ℚ) :
    weighted_dilation_alg_hom w c P = ∑ m ∈ P.support.image (Finsupp.weight w),
      c ^ m • weightedHomogeneousComponent w m P := by
  conv_lhs => rw [← weighted_homogeneous_decomposition_integral_closure_weighted_homogeneous w P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ weighted_dilation_on_homogeneous w c
    (weightedHomogeneousComponent_isWeightedHomogeneous m P)

private lemma weighted_dilation_inverse {c : ℚ} (hc : c ≠ 0) (P : MvPolynomial σ ℚ) :
    weighted_dilation_alg_hom w c (weighted_dilation_alg_hom w c⁻¹ P) = P := by
  have h : (weighted_dilation_alg_hom w c).comp (weighted_dilation_alg_hom w c⁻¹) = AlgHom.id ℚ _ := by
    ext s
    have hX := isWeightedHomogeneous_X ℚ w s
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_id, id_eq,
      weighted_dilation_on_homogeneous w _ hX, map_smul, smul_smul, ← mul_pow,
      inv_mul_cancel₀ hc, one_pow, one_smul]
  exact DFunLike.congr_fun h P

variable (𝔭 : Ideal (MvPolynomial σ ℚ)) in
private def integral_closure_ideal_integral_closure_weighted_homogeneous : Ideal (MvPolynomial σ ℚ) where
  carrier := {P | ∀ y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭), IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y →
    IsInteger (MvPolynomial σ ℚ ⧸ 𝔭) (algebraMap _ _ (Ideal.Quotient.mk 𝔭 P) * y)}
  add_mem' {P Q} hP hQ y hy := by
    simpa [add_mul] using isInteger_add (hP y hy) (hQ y hy)
  zero_mem' y _ := by simpa using isInteger_zero
  smul_mem' Q P hP y hy := by
    rw [smul_eq_mul, map_mul, map_mul, mul_assoc]
    exact isInteger_mul ⟨_, rfl⟩ (hP y hy)

private lemma constant_map_compat (𝔭 : Ideal (MvPolynomial σ ℚ)) (q : ℚ) :
    algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (C q)) =
      algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) q := by
  rw [IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
  rfl

private lemma linear_independence_from_scaling (hV : linear_independence_submodule) {V : Type} [AddCommGroup V]
    [Module ℚ V] (U : Submodule ℚ V) (T : Finset ℕ) (x : ℕ → V)
    (hx : ∀ c : ℚ, c ≠ 0 → ∑ m ∈ T, c ^ m • x m ∈ U) : ∀ m ∈ T, x m ∈ U := by
  intro m hm
  have := hV ℚ V U (T.image (↑)) (fun i ↦ x i.toNat) (fun c hc ↦ by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Nat.cast_injective h]
    simpa using hx c hc) m (Finset.mem_image_of_mem _ hm)
  simpa using this

section grading_automorphism

variable {w} {𝔭 : Ideal (MvPolynomial σ ℚ)}
  (h_intro_var_16 : ∀ P ∈ 𝔭, ∀ m, weightedHomogeneousComponent w m P ∈ 𝔭)
include h_intro_var_16

private lemma dilation_preserves_ideal (c : ℚ) {P : MvPolynomial σ ℚ} (hP : P ∈ 𝔭) :
    weighted_dilation_alg_hom w c P ∈ 𝔭 := by
  rw [weighted_dilation_expansion]
  exact Ideal.sum_mem _ fun m _ ↦ Submodule.smul_of_tower_mem _ _ (h_intro_var_16 P hP m)

private noncomputable def dilation_quotient_alg_hom (c : ℚ) :
    MvPolynomial σ ℚ ⧸ 𝔭 →ₐ[ℚ] MvPolynomial σ ℚ ⧸ 𝔭 :=
  Ideal.quotientMapₐ 𝔭 (weighted_dilation_alg_hom w c) fun _ hP ↦ dilation_preserves_ideal h_intro_var_16 c hP

private lemma dilation_quotient_commutes (c : ℚ) (P : MvPolynomial σ ℚ) :
    dilation_quotient_alg_hom h_intro_var_16 c (Ideal.Quotient.mk 𝔭 P) = Ideal.Quotient.mk 𝔭 (weighted_dilation_alg_hom w c P) :=
  rfl

private lemma scalar_mul_inv_scalar_mul_eq_id {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    dilation_quotient_alg_hom h_intro_var_16 c (dilation_quotient_alg_hom h_intro_var_16 c⁻¹ a) = a := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [dilation_quotient_commutes, dilation_quotient_commutes, weighted_dilation_inverse w hc]

private lemma scalar_mul_injective {c : ℚ} (hc : c ≠ 0) :
    Function.Injective (dilation_quotient_alg_hom h_intro_var_16 c) := by
  refine Function.LeftInverse.injective (g := dilation_quotient_alg_hom h_intro_var_16 c⁻¹) fun a ↦ ?_
  simpa using scalar_mul_inv_scalar_mul_eq_id h_intro_var_16 (inv_ne_zero hc) a

variable [𝔭.IsPrime]

private noncomputable def fraction_ring_scalar_lift {c : ℚ} (hc : c ≠ 0) :
    FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) →+* FractionRing (MvPolynomial σ ℚ ⧸ 𝔭) :=
  IsFractionRing.lift (g := (algebraMap _ _).comp (dilation_quotient_alg_hom h_intro_var_16 c).toRingHom)
    fun _ _ hab ↦ scalar_mul_injective h_intro_var_16 hc (IsFractionRing.injective _
      (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) hab)

private lemma fraction_ring_scalar_lift_algebra_map {c : ℚ} (hc : c ≠ 0) (a : MvPolynomial σ ℚ ⧸ 𝔭) :
    fraction_ring_scalar_lift h_intro_var_16 hc (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) a) =
      algebraMap _ _ (dilation_quotient_alg_hom h_intro_var_16 c a) :=
  IsFractionRing.lift_algebraMap _ _

private lemma fraction_ring_scalar_lift_inverse {c : ℚ} (hc : c ≠ 0) (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :
    fraction_ring_scalar_lift h_intro_var_16 hc (fraction_ring_scalar_lift h_intro_var_16 (inv_ne_zero hc) y) = y := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ ℚ ⧸ 𝔭) y
  simp only [map_div₀, fraction_ring_scalar_lift_algebra_map, scalar_mul_inv_scalar_mul_eq_id h_intro_var_16 hc]

private lemma fraction_ring_scalar_preserves_integral {c : ℚ} (hc : c ≠ 0)
    {y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)} (hy : IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) y) :
    IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) (fraction_ring_scalar_lift h_intro_var_16 hc y) :=
  hy.map_of_comp_eq (dilation_quotient_alg_hom h_intro_var_16 c).toRingHom (fraction_ring_scalar_lift h_intro_var_16 hc)
    (RingHom.ext fun a ↦ (fraction_ring_scalar_lift_algebra_map h_intro_var_16 hc a).symm)

private lemma weighted_dilation_preserves_integral_closure_ideal {c : ℚ} (hc : c ≠ 0) {P : MvPolynomial σ ℚ}
    (hP : P ∈ integral_closure_ideal_integral_closure_weighted_homogeneous 𝔭) : weighted_dilation_alg_hom w c P ∈ integral_closure_ideal_integral_closure_weighted_homogeneous 𝔭 := by
  intro y hy
  obtain ⟨s, hs⟩ := hP _ (fraction_ring_scalar_preserves_integral h_intro_var_16 (inv_ne_zero hc) hy)
  refine ⟨dilation_quotient_alg_hom h_intro_var_16 c s, ?_⟩
  have := congrArg (fraction_ring_scalar_lift h_intro_var_16 hc) hs
  rwa [fraction_ring_scalar_lift_algebra_map, map_mul, fraction_ring_scalar_lift_algebra_map, fraction_ring_scalar_lift_inverse,
    dilation_quotient_commutes] at this

end grading_automorphism

theorem main_implication_chain : main_implication_chain_a_integral_closure_weighted_homogeneous := by
  intro evaluate_at_onepoint hV σ _ w 𝔭 _ h_intro_var_16 x hx
  have : Algebra.FiniteType ℚ (MvPolynomial σ ℚ ⧸ 𝔭) :=
    .of_surjective (Ideal.Quotient.mkₐ ℚ 𝔭) (Ideal.Quotient.mkₐ_surjective ℚ 𝔭)
  have hfin := (evaluate_at_onepoint ℚ (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
    (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))).1
  obtain ⟨t, ht⟩ := hfin.fg_top
  obtain ⟨⟨b, hb⟩, hbt⟩ := exist_integer_multiples (nonZeroDivisors (MvPolynomial σ ℚ ⧸ 𝔭)) t
    (fun y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) ↦
      (y : FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)))
  have h_linear_comb_integral (y : integralClosure (MvPolynomial σ ℚ ⧸ 𝔭) (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))) :
      IsInteger (MvPolynomial σ ℚ ⧸ 𝔭)
        (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) b * (y : FractionRing _)) := by
    have hy : y ∈ Submodule.span _ (t : Set _) := ht ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz => simpa [Algebra.smul_def] using hbt z hz
    | zero => simpa using isInteger_zero
    | add z z' _ _ h h' => simpa [mul_add] using isInteger_add h h'
    | smul r z _ h =>
      rw [Subalgebra.coe_smul, mul_smul_comm]
      exact isInteger_smul h
  obtain ⟨B, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hB : B ∈ integral_closure_ideal_integral_closure_weighted_homogeneous 𝔭 := fun y hy ↦ h_linear_comb_integral ⟨y, hy⟩
  have b_not_in_p : B ∉ 𝔭 := fun h ↦
    nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 h)
  have hcomp := linear_independence_from_scaling hV ((integral_closure_ideal_integral_closure_weighted_homogeneous 𝔭).restrictScalars ℚ)
    (B.support.image (Finsupp.weight w)) (fun m ↦ weightedHomogeneousComponent w m B)
    fun c hc ↦ by
      rw [← weighted_dilation_expansion]
      exact weighted_dilation_preserves_integral_closure_ideal h_intro_var_16 hc hB
  obtain ⟨d, h_moller_2, d_in_weight_image⟩ : ∃ d ∈ B.support.image (Finsupp.weight w),
      weightedHomogeneousComponent w d B ∉ 𝔭 := by
    by_contra! h
    exact b_not_in_p (weighted_homogeneous_decomposition_integral_closure_weighted_homogeneous w B ▸ Ideal.sum_mem _ h)
  set h := weightedHomogeneousComponent w d B
  have sl2_lower_nonzero : h.IsWeightedHomogeneous w d := weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have ha0 : algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 h) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2
      fun h0 ↦ d_in_weight_image (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨s₀, hs₀⟩ := hcomp d h_moller_2 x hx
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective s₀
  have hxe : x = ∑ m ∈ P.support.image (Finsupp.weight w),
      algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h) := by
    rw [← Finset.sum_div, ← map_sum, ← map_sum, weighted_homogeneous_decomposition_integral_closure_weighted_homogeneous, hs₀,
      mul_div_cancel_left₀ _ ha0]
  refine ⟨h, d, sl2_lower_nonzero, d_in_weight_image, P.support.image (Finsupp.weight w),
    fun m ↦ weightedHomogeneousComponent w m P,
    fun m ↦ weightedHomogeneousComponent_isWeightedHomogeneous _ _, hxe, ?_⟩
  let U : Submodule ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) :=
    { carrier := {z | IsIntegral (MvPolynomial σ ℚ ⧸ 𝔭) z}
      add_mem' := IsIntegral.add
      zero_mem' := isIntegral_zero
      smul_mem' := fun q z hz ↦ by
        change IsIntegral _ (q • z)
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ (MvPolynomial σ ℚ ⧸ 𝔭)]
        exact isIntegral_algebraMap.mul hz }
  refine linear_independence_from_scaling hV U _ _ fun c hc ↦ ?_
  have key : ∑ m ∈ P.support.image (Finsupp.weight w), c ^ m •
      (algebraMap _ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭))
        (Ideal.Quotient.mk 𝔭 (weightedHomogeneousComponent w m P)) /
      algebraMap _ _ (Ideal.Quotient.mk 𝔭 h)) = c ^ d • fraction_ring_scalar_lift h_intro_var_16 hc x := by
    have hc' : algebraMap ℚ (FractionRing (MvPolynomial σ ℚ ⧸ 𝔭)) c ≠ 0 := (map_ne_zero _).2 hc
    rw [hxe, map_sum]
    simp only [Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_div₀, fraction_ring_scalar_lift_algebra_map, fraction_ring_scalar_lift_algebra_map, dilation_quotient_commutes,
      dilation_quotient_commutes, weighted_dilation_on_homogeneous w c sl2_lower_nonzero,
      weighted_dilation_on_homogeneous w c
        (weightedHomogeneousComponent_isWeightedHomogeneous m P), smul_eq_C_mul, smul_eq_C_mul]
    simp only [map_mul, constant_map_compat, map_pow]
    field_simp
  exact key ▸ U.smul_mem _ (fraction_ring_scalar_preserves_integral h_intro_var_16 hc hx)

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
