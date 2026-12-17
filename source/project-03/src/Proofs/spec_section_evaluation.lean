module

public import Proofs.gaussian_theta_fderiv

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct CartesianMonoidalCategory
  MonObj GrpObj

open geometrically_integral_proper_over_spec (evaluate_section spec_over_point)

variable {Y : Scheme.{0}}

private def spec_ring_hom (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V) : Γ(Y, V) →+* ℂ :=
  (p.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

private lemma evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V)
    (s : Γ(Y, V)) : evaluate_section p V s = spec_ring_hom p V h s := by
  simp only [geometrically_integral_proper_over_spec.evaluate_section, h, ↓reduceDIte, spec_ring_hom, CommRingCat.hom_comp,
    RingHom.comp_apply]

private lemma restriction_compat (p : Spec (.of ℂ) ⟶ Y) {V V' : Y.Opens} (hle : V' ≤ V)
    (h : ⊤ ≤ p ⁻¹ᵁ V') (s : Γ(Y, V)) :
    evaluate_section p V' (Y.presheaf.map (homOfLE hle).op s) = evaluate_section p V s := by
  have h' : ⊤ ≤ p ⁻¹ᵁ V := h.trans (p.preimage_mono hle)
  rw [evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms p V' h, evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms p V h', spec_ring_hom, spec_ring_hom,
    ← Scheme.Hom.map_appLE p h (homOfLE hle).op]
  rfl

private lemma pullback_compat {Y' : Scheme.{0}} (p : Spec (.of ℂ) ⟶ Y') (f : Y' ⟶ Y)
    (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ V)) (s : Γ(Y, V)) :
    evaluate_section p (f ⁻¹ᵁ V) (f.app V s) = evaluate_section (p ≫ f) V s := by
  rw [evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms p (f ⁻¹ᵁ V) h, evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms (p ≫ f) V h]
  exact (congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom s)
    (Scheme.Hom.comp_appLE p f V ⊤ h)).symm

private lemma Spec_map_x {R : CommRingCat.{0}} (φ : R ⟶ .of ℂ) (x : Γ(Spec R, ⊤)) :
    evaluate_section (Spec.map φ) ⊤ x = φ ((Scheme.ΓSpecIso R).hom x) := by
  have h : ⊤ ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec R).Opens) := le_rfl
  rw [evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms _ _ h, spec_ring_hom]
  change ((Spec.map φ).appLE ⊤ (Spec.map φ ⁻¹ᵁ ⊤) le_rfl ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom x = _
  rw [Scheme.Hom.appLE_eq_app]
  exact congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_naturality φ)

private lemma basicOpen_nonvanishing (p : Spec (.of ℂ) ⟶ Y) {V : Y.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ V) (r : Γ(Y, V)) : ⊤ ≤ p ⁻¹ᵁ Y.basicOpen r ↔ evaluate_section p V r ≠ 0 := by
  have e : p ⁻¹ᵁ Y.basicOpen r = (Spec (.of ℂ)).basicOpen (p.appLE V ⊤ h r) := by
    rw [Scheme.basicOpen_appLE, top_inf_eq]
  rw [e, evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms p V h, spec_ring_hom, CommRingCat.hom_comp, RingHom.comp_apply]
  constructor
  · intro hx h0
    have hz : p.appLE V ⊤ h r = 0 := by
      apply (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact h0
    rw [hz, Scheme.basicOpen_zero] at hx
    exact (hx (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)).elim
  · intro h0
    have hu : IsUnit (p.appLE V ⊤ h r) := by
      have : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom
          (p.appLE V ⊤ h r))) := (isUnit_iff_ne_zero.mpr h0).map _
      simpa using this
    rw [Scheme.basicOpen_of_isUnit _ hu]

private lemma affine_open_factorization_gaussian_theta_transformations (p : Spec (.of ℂ) ⟶ Y) {W : Y.Opens} (hW : IsAffineOpen W)
    (h : ⊤ ≤ p ⁻¹ᵁ W) : Spec.map (CommRingCat.ofHom (spec_ring_hom p W h)) ≫ hW.fromSpec = p := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec p hW (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e
  rw [spec_ring_hom, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, e, ← Category.assoc,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

variable {F : Type} [Field F]

private def affine_section_ring_map (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    CommRingCat.of F ⟶ Γ(A.toOver.left, W) :=
  Spec.preimage (hW.fromSpec ≫ A.toOver.hom)

private def affine_section_type (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (_ : IsAffineOpen W) :
    Type :=
  Γ(A.toOver.left, W)

private instance affine_section_comm_ring (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : CommRing (affine_section_type A hW) :=
  inferInstanceAs (CommRing Γ(A.toOver.left, W))

private instance affine_section_algebra (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Algebra F (affine_section_type A hW) :=
  (affine_section_ring_map A hW).hom.toAlgebra

private def adjoin_subalgebra (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    Spec (.of (affine_section_type A hW)) ⟶ A.toOver.left :=
  hW.fromSpec

private lemma affine_open_triangle (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    adjoin_subalgebra A hW ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap F (affine_section_type A hW))) :=
  (Spec.map_preimage (hW.fromSpec ≫ A.toOver.hom)).symm

private def eval_sum_hom_to_A (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    affine_section_type A hW →+* ℂ :=
  spec_ring_hom p.left W h

private lemma spec_map_restriction_factors_through_point (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (eval_sum_hom_to_A A hW p h)) ≫ adjoin_subalgebra A hW = p.left :=
  affine_open_factorization_gaussian_theta_transformations p.left hW h

private lemma restriction_ring_hom_compatible_with_embedding (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    (eval_sum_hom_to_A A hW p h).comp (algebraMap F (affine_section_type A hW)) = emb := by
  have e : Spec.map (CommRingCat.ofHom ((eval_sum_hom_to_A A hW p h).comp (algebraMap F (affine_section_type A hW)))) =
      Spec.map (CommRingCat.ofHom emb) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← affine_open_triangle, ← Category.assoc,
      spec_map_restriction_factors_through_point, Over.w p]
    rfl
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

private abbrev aff_open_tensor_spec_over (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (affine_section_type A hW ⊗[F] affine_section_type A hW))))

private lemma left_include_composes_to_algebra_map_spec (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      affine_section_type A hW →+* affine_section_type A hW ⊗[F] affine_section_type A hW)) ≫ adjoin_subalgebra A hW) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (affine_section_type A hW ⊗[F] affine_section_type A hW))) := by
  rw [Category.assoc, affine_open_triangle, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private lemma right_include_composes_to_algebra_map_spec (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      affine_section_type A hW →ₐ[F] affine_section_type A hW ⊗[F] affine_section_type A hW).toRingHom) ≫ adjoin_subalgebra A hW) ≫
      A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (affine_section_type A hW ⊗[F] affine_section_type A hW))) := by
  rw [Category.assoc, affine_open_triangle, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private def tensor_square_to_over_left (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    aff_open_tensor_spec_over A hW ⟶ A.toOver :=
  Over.homMk _ (left_include_composes_to_algebra_map_spec A hW)

private def tensor_square_to_over_right (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    aff_open_tensor_spec_over A hW ⟶ A.toOver :=
  Over.homMk _ (right_include_composes_to_algebra_map_spec A hW)

private def tensor_square_to_over_diagonal (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    aff_open_tensor_spec_over A hW ⟶ A.toOver :=
  lift (tensor_square_to_over_right A hW) (tensor_square_to_over_left A hW ≫ ι) ≫ μ

private def point_as_f_algebra_hom (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    letI := emb.toAlgebra
    affine_section_type A hW →ₐ[F] ℂ :=
  letI := emb.toAlgebra
  { eval_sum_hom_to_A A hW p h with
    commutes' := fun c => RingHom.congr_fun (restriction_ring_hom_compatible_with_embedding A hW p h) c }

private def tensor_product_of_two_points_ring_hom (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : spec_over_point emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    affine_section_type A hW ⊗[F] affine_section_type A hW →+* ℂ :=
  letI := emb.toAlgebra
  (Algebra.TensorProduct.productMap (point_as_f_algebra_hom A hW p hp) (point_as_f_algebra_hom A hW q hq)).toRingHom

private lemma tensor_product_eval_on_pure_tensor (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : spec_over_point emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) (a c : affine_section_type A hW) :
    tensor_product_of_two_points_ring_hom A hW p hp q hq (a ⊗ₜ c) = eval_sum_hom_to_A A hW p hp a * eval_sum_hom_to_A A hW q hq c :=
  rfl

private lemma tensor_eval_extends_embedding (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : spec_over_point emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    (tensor_product_of_two_points_ring_hom A hW p hp q hq).comp (algebraMap F (affine_section_type A hW ⊗[F] affine_section_type A hW)) = emb := by
  let := emb.toAlgebra
  exact RingHom.ext fun x =>
    (Algebra.TensorProduct.productMap (point_as_f_algebra_hom A hW p hp) (point_as_f_algebra_hom A hW q hq)).commutes x

private lemma tensor_eval_spec_factors_through_embedding (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : spec_over_point emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (tensor_product_of_two_points_ring_hom A hW p hp q hq)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (affine_section_type A hW ⊗[F] affine_section_type A hW))) =
      Spec.map (CommRingCat.ofHom emb) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, tensor_eval_extends_embedding]

private def pair_of_points_to_tensor_square_over (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : spec_over_point emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) : spec_over_point emb ⟶ aff_open_tensor_spec_over A hW :=
  Over.homMk (Spec.map (CommRingCat.ofHom (tensor_product_of_two_points_ring_hom A hW p hp q hq))) (tensor_eval_spec_factors_through_embedding A hW p hp q hq)

private lemma pair_to_tensor_then_diagonal_equals_first_point (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : spec_over_point emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    pair_of_points_to_tensor_square_over A hW p hp q hq ≫ tensor_square_to_over_left A hW = p := by
  have e : (tensor_product_of_two_points_ring_hom A hW p hp q hq).comp Algebra.TensorProduct.includeLeftRingHom =
      eval_sum_hom_to_A A hW p hp := by
    ext a
    simp [tensor_product_of_two_points_ring_hom, point_as_f_algebra_hom]
  ext1
  change Spec.map (CommRingCat.ofHom (tensor_product_of_two_points_ring_hom A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ adjoin_subalgebra A hW) = p.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, spec_map_restriction_factors_through_point]

private lemma restriction_composition_identity (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : spec_over_point emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : spec_over_point emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    pair_of_points_to_tensor_square_over A hW p hp q hq ≫ tensor_square_to_over_right A hW = q := by
  have e : (tensor_product_of_two_points_ring_hom A hW p hp q hq).comp (Algebra.TensorProduct.includeRight :
      affine_section_type A hW →ₐ[F] affine_section_type A hW ⊗[F] affine_section_type A hW).toRingHom = eval_sum_hom_to_A A hW q hq := by
    ext c
    simp [tensor_product_of_two_points_ring_hom, point_as_f_algebra_hom]
  ext1
  change Spec.map (CommRingCat.ofHom (tensor_product_of_two_points_ring_hom A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      affine_section_type A hW →ₐ[F] affine_section_type A hW ⊗[F] affine_section_type A hW).toRingHom) ≫ adjoin_subalgebra A hW) = q.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, spec_map_restriction_factors_through_point]

private lemma restriction_difference_composition (A : geometrically_integral_proper_over_spec F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (P Q : A.morphism_group emb)
    (hp : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W) (hq : ⊤ ≤ (Additive.toMul Q).left ⁻¹ᵁ W) :
    pair_of_points_to_tensor_square_over A hW _ hp _ hq ≫ tensor_square_to_over_diagonal A hW = Additive.toMul (Q - P) := by
  rw [tensor_square_to_over_diagonal, ← Category.assoc, comp_lift, restriction_composition_identity, ← Category.assoc,
    pair_to_tensor_then_diagonal_equals_first_point]
  rfl

private lemma has_deriv_at_difference_zero (A : geometrically_integral_proper_over_spec F) {emb : F →+* ℂ}
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) (P : A.morphism_group emb) (to_multilinear_map : ℂ → A.morphism_group emb)
    (hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W)
    (h_separation_3 : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (to_multilinear_map x)).left ⁻¹ᵁ W)
    (homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => evaluate_section (Additive.toMul (to_multilinear_map x)).left W c) 0 0)
    {U : A.toOver.left.Opens} (s : Γ(A.toOver.left, U))
    (hU : ⊤ ≤ (Additive.toMul (to_multilinear_map 0 - P)).left ⁻¹ᵁ U) :
    HasDerivAt (fun x => evaluate_section (Additive.toMul (to_multilinear_map x - P)).left U s) 0 0 := by
  classical
  let Φ : affine_section_type A hW ⊗[F] affine_section_type A hW → ℂ → ℂ := fun y x =>
    if hq : ⊤ ≤ (Additive.toMul (to_multilinear_map x)).left ⁻¹ᵁ W then
      tensor_product_of_two_points_ring_hom A hW (Additive.toMul P) hP (Additive.toMul (to_multilinear_map x)) hq y else 0
  have hΦ : ∀ y, HasDerivAt (Φ y) 0 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a c =>
      have e : Φ (a ⊗ₜ c) =ᶠ[𝓝 0] fun x => eval_sum_hom_to_A A hW (Additive.toMul P) hP a *
          evaluate_section (Additive.toMul (to_multilinear_map x)).left W c := by
        filter_upwards [h_separation_3] with x hx
        simp only [Φ, hx, ↓reduceDIte, tensor_product_eval_on_pure_tensor]
        congr 1
        exact (evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms _ W hx c).symm
      simpa using
        ((homogeneous_lift_valuation_coefficient_matrix_encoding c).const_mul (eval_sum_hom_to_A A hW (Additive.toMul P) hP a)).congr_of_eventuallyEq e
    | add y z hy hz =>
      have e : Φ (y + z) =ᶠ[𝓝 0] fun x => Φ y x + Φ z x := by
        filter_upwards [h_separation_3] with x hx
        simp only [Φ, hx, ↓reduceDIte, map_add]
      simpa using (hy.add hz).congr_of_eventuallyEq e
  have zero_character_bounded_denominator : ⊤ ≤ (Additive.toMul (to_multilinear_map 0)).left ⁻¹ᵁ W := h_separation_3.self_of_nhds
  have moller_character_formula := restriction_difference_composition A hW P (to_multilinear_map 0) hP zero_character_bounded_denominator
  have norm_nonneg_z : (pair_of_points_to_tensor_square_over A hW _ hP _ zero_character_bounded_denominator).left.base (default : Spec (.of ℂ)) ∈
      (tensor_square_to_over_diagonal A hW).left ⁻¹ᵁ U := by
    have := hU (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
    rw [← moller_character_formula] at this
    exact this
  obtain ⟨r, h_inv_two_real_le_one, hr0⟩ := (isAffineOpen_top (Spec (.of (affine_section_type A hW ⊗[F] affine_section_type A hW))))
    |>.exists_basicOpen_le (V := (tensor_square_to_over_diagonal A hW).left ⁻¹ᵁ U) ⟨_, norm_nonneg_z⟩ trivial
  have complex_sign_to_zmod2 : ∀ x (hq : ⊤ ≤ (Additive.toMul (to_multilinear_map x)).left ⁻¹ᵁ W)
      (y : Γ(Spec (.of (affine_section_type A hW ⊗[F] affine_section_type A hW)), ⊤)),
      evaluate_section (pair_of_points_to_tensor_square_over A hW _ hP _ hq).left ⊤ y =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
    intro x hq y
    change evaluate_section (Spec.map (CommRingCat.ofHom _)) ⊤ y = _
    rw [Spec_map_x]
    simp only [Φ, hq, ↓reduceDIte]
    rfl
  have hmem : ∀ x (hq : ⊤ ≤ (Additive.toMul (to_multilinear_map x)).left ⁻¹ᵁ W),
      (⊤ ≤ (pair_of_points_to_tensor_square_over A hW _ hP _ hq).left ⁻¹ᵁ (Spec _).basicOpen r ↔
        Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0) := by
    intro x hq
    refine (basicOpen_nonvanishing (V := ⊤) (pair_of_points_to_tensor_square_over A hW _ hP _ hq).left
      (fun _ _ => trivial) r).trans ?_
    rw [complex_sign_to_zmod2 x hq]
  have h0 : Φ ((Scheme.ΓSpecIso _).hom r) 0 ≠ 0 := (hmem 0 zero_character_bounded_denominator).mp fun y _ => by
    rw [Subsingleton.elim (α := Spec (.of ℂ)) y default]
    exact hr0
  have kernel_nonzero : ∀ᶠ x in 𝓝 (0 : ℂ), Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0 :=
    (hΦ _).continuousAt.eventually_ne h0
  obtain ⟨⟨b, m⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers r)
    ((Spec _).presheaf.map (homOfLE h_inv_two_real_le_one).op ((tensor_square_to_over_diagonal A hW).left.app U s))
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp m.2
  have key := IsLocalization.mk'_spec (Γ(Spec (.of (affine_section_type A hW ⊗[F] affine_section_type A hW)),
    (Spec _).basicOpen r)) b m
  dsimp only at hb
  rw [hb, ← hn, map_pow] at key
  have e : (fun x => evaluate_section (Additive.toMul (to_multilinear_map x - P)).left U s) =ᶠ[𝓝 0]
      fun x => Φ ((Scheme.ΓSpecIso _).hom b) x / Φ ((Scheme.ΓSpecIso _).hom r) x ^ n := by
    filter_upwards [h_separation_3, kernel_nonzero] with x hq hx
    have hm := (hmem x hq).mpr hx
    have hd := restriction_difference_composition A hW P (to_multilinear_map x) hP hq
    have halg : ∀ y, evaluate_section (pair_of_points_to_tensor_square_over A hW _ hP _ hq).left ((Spec _).basicOpen r)
        (algebraMap Γ(Spec (.of (affine_section_type A hW ⊗[F] affine_section_type A hW)), ⊤)
          Γ(Spec (.of (affine_section_type A hW ⊗[F] affine_section_type A hW)),
            (Spec (.of (affine_section_type A hW ⊗[F] affine_section_type A hW))).basicOpen r) y) =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
      intro y
      rw [← complex_sign_to_zmod2 x hq y]
      exact restriction_compat _ (Scheme.basicOpen_le _ r) hm y
    have hs : evaluate_section (pair_of_points_to_tensor_square_over A hW _ hP _ hq).left ((Spec _).basicOpen r)
        ((Spec _).presheaf.map (homOfLE h_inv_two_real_le_one).op ((tensor_square_to_over_diagonal A hW).left.app U s)) =
        evaluate_section (Additive.toMul (to_multilinear_map x - P)).left U s := by
      rw [restriction_compat _ h_inv_two_real_le_one hm,
        pullback_compat _ _ _ (hm.trans (Scheme.Hom.preimage_mono _ h_inv_two_real_le_one)), ← hd]
      rfl
    have v := congrArg (spec_ring_hom (pair_of_points_to_tensor_square_over A hW _ hP _ hq).left _ hm) key
    rw [map_mul, map_pow] at v
    simp only [← evaluate_section_eq_spec_ring_hom_abelian_scheme_morphisms _ _ hm] at v
    rw [halg, halg, hs] at v
    rw [eq_div_iff (pow_ne_zero _ hx)]
    exact v
  have hq' : HasDerivAt (fun x => Φ ((Scheme.ΓSpecIso _).hom b) x /
      Φ ((Scheme.ΓSpecIso _).hom r) x ^ n) 0 0 := by
    convert (hΦ _).div ((hΦ _).pow n) (pow_ne_zero n h0) using 1
    simp
  exact hq'.congr_of_eventuallyEq e

theorem nonvanishing_fderiv_on_affine_open_gaussian_theta_transformations_3 : nonvanishing_fderiv_on_affine_open_gaussian_theta_transformations_2 := by
  intro F _ A emb U t u N M hM exp_nilpotent_intertiner hN W _ hW z₀ hz₀ v boolean_component_weight
  by_contra hcon
  push Not at hcon
  let v' : Fin A.dim → ℂ := N.mulVec ((M : ℂ)⁻¹ • v)
  let P : A.morphism_group emb := A.scaled_period_map u N M z₀
  let to_multilinear_map : ℂ → A.morphism_group emb := fun x => A.scaled_period_map u N M (z₀ + x • v)
  have h_diff_eq_scalar : ∀ x, to_multilinear_map x - P = u (x • v') := by
    intro x
    change u _ - u _ = u _
    rw [smul_add, Matrix.mulVec_add, map_add, add_sub_cancel_left, smul_comm,
      Matrix.mulVec_smul]
  have hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W := hz₀.self_of_nhds
  have h_separation_3 : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (to_multilinear_map x)).left ⁻¹ᵁ W := by
    have hl : Tendsto (fun x : ℂ => z₀ + x • v) (𝓝 0) (𝓝 z₀) := by
      have : Continuous (fun x : ℂ => z₀ + x • v) := by fun_prop
      simpa using this.tendsto 0
    exact hl.eventually hz₀
  let L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' N ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))
  have hL : ∀ z, L z = N.mulVec ((M : ℂ)⁻¹ • z) := fun z => by
    simp [L, Matrix.toLin'_apply, Matrix.mulVec_smul]
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => evaluate_section (Additive.toMul (to_multilinear_map x)).left W c) 0 0 := by
    intro c
    obtain ⟨hopen, hdiff⟩ := exp_nilpotent_intertiner.complex_analytic_subalgebra_discriminant_fiber_algebra W c
    have image_in_v : L z₀ ∈ {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ W} := by
      change ⊤ ≤ (Additive.toMul (u (L z₀))).left ⁻¹ᵁ W
      rw [hL]
      exact hP
    have h_diff_comp := (hdiff.differentiableAt (hopen.mem_nhds image_in_v)).comp z₀ L.differentiableAt
    have h_sum_elim_eq : (fun z => evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W c) =
        (fun z => evaluate_section (Additive.toMul (u z)).left W c) ∘ L := by
      funext z
      simp only [Function.comp, hL]
      rfl
    have hg : HasFDerivAt (fun z => evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W c)
        (fderiv ℂ (fun z => evaluate_section (Additive.toMul (A.scaled_period_map u N M z)).left W c) z₀)
        z₀ := by
      rw [h_sum_elim_eq]
      exact h_diff_comp.hasFDerivAt
    have has_deriv_at_smul_single : HasDerivAt (fun x : ℂ => z₀ + x • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z₀
    have := hg.comp_hasDerivAt_of_eq (0 : ℂ) has_deriv_at_smul_single (by simp)
    rw [hcon c] at this
    exact this
  have h_bound_42 : ⊤ ≤ (Additive.toMul (to_multilinear_map 0 - P)).left ⁻¹ᵁ U := by
    rw [h_diff_eq_scalar, zero_smul]
    exact exp_nilpotent_intertiner.zero_mem
  have hi : ∀ i,
      HasDerivAt (fun x : ℂ => evaluate_section (Additive.toMul (u (x • v'))).left U (t i)) 0 0 := by
    intro i
    have := has_deriv_at_difference_zero A hW P to_multilinear_map hP h_separation_3 homogeneous_lift_valuation_coefficient_matrix_encoding (t i) h_bound_42
    simpa only [h_diff_eq_scalar] using this
  have hs : HasDerivAt (fun x : ℂ => x • v') v' 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v'
  have hT := exp_nilpotent_intertiner.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hs (by simp)
  have cons_le_sum_pairs : v' = 0 := by
    funext i
    simpa using (hasDerivAt_pi.mp hT i).unique (hi i)
  have h_s_c_ne_zero : (M : ℂ)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')) boolean_component_weight
  exact hN (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, h_s_c_ne_zero, cons_le_sum_pairs⟩)

end bounded_height_framework.gaussian_theta_transformations
