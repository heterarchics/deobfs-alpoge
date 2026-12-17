module
public import Proofs.formal_group_weierstrass

public section

namespace valuation_height_bounds_4

open Polynomial WeierstrassCurve

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private noncomputable def ring_hom_to_algebra_hom {A B : Type*} [Ring A] [Ring B] [Algebra (ZMod p) A]
    [Algebra (ZMod p) B] (f : A →+* B) : A →ₐ[ZMod p] B where
  __ := f
  commutes' c := RingHom.congr_fun
    (RingHom.ext_zmod (f.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) B)) c

private noncomputable def frobenius_as_algebra_hom (F : Type*) [Field F] [Algebra (ZMod p) F] :
    F →ₐ[ZMod p] F :=
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  ring_hom_to_algebra_hom (frobenius F p)

private lemma frobenius_sends_to_pow_p (F : Type*) [Field F] [Algebra (ZMod p) F] (z : F) :
    frobenius_as_algebra_hom (p := p) F z = z ^ p := rfl

private lemma frobenius_commutes_with_algebra_hom {F K : Type*} [Field F] [Field K] [Algebra (ZMod p) F]
    [Algebra (ZMod p) K] (g : F →ₐ[ZMod p] K) (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p) :
    g.comp (frobenius_as_algebra_hom F) = φ.comp g :=
  AlgHom.ext fun z => by simp [frobenius_sends_to_pow_p, hφ]

private lemma scalar_action_commutes_with_point_map {K L : Type} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K)
    (ψ : L →ₐ[ZMod p] L) (g : K →ₐ[ZMod p] L) (hg : g.comp φ = ψ.comp g) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) g (frobenius_linear_combination W φ i j l P) =
      frobenius_linear_combination W ψ i j l (Affine.Point.map (W' := W) g P) := by
  have h : ∀ Q, Affine.Point.map (W' := W) g (Affine.Point.map (W' := W) φ Q) =
      Affine.Point.map (W' := W) ψ (Affine.Point.map (W' := W) g Q) := fun Q => by
    rw [Affine.Point.map_map, Affine.Point.map_map, hg]
  simp only [frobenius_linear_combination, map_add, map_zsmul, h]

private lemma scalar_action_negation {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) :
    frobenius_linear_combination W φ i j l (-P) = -frobenius_linear_combination W φ i j l P := by
  simp only [frobenius_linear_combination, map_neg, smul_neg, neg_add]

private lemma point_map_x_coordinate {K L : Type} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] (W : WeierstrassCurve (ZMod p)) (g : K →ₐ[ZMod p] L)
    (Q : (W.baseChange K).toAffine.Point) (n : Fin 2) :
    (Affine.Point.map (W' := W) g Q).xRep n = g (Q.xRep n) := by
  rcases Q with _ | ⟨x, y, h⟩
  · show (Affine.Point.map (W' := W) g 0).xRep n = g ((0 : (W.baseChange K).toAffine.Point).xRep n)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases n <;> simp
  · fin_cases n <;> simp [Affine.Point.xRep, Affine.Point.map_some]

private noncomputable def function_field_x (W : WeierstrassCurve (ZMod p)) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ X)

private noncomputable def function_field_y (W : WeierstrassCurve (ZMod p)) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.root _)

private lemma generic_point_satisfies_equation (W : WeierstrassCurve (ZMod p)) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Equation (function_field_x W) (function_field_y W) := by
  have h0 : AdjoinRoot.mk W.toAffine.polynomial (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := AdjoinRoot.mk_self
  have h := congrArg (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) h0
  rw [Affine.equation_iff']
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  simp only [function_field_x, function_field_y, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, IsScalarTower.algebraMap_apply (ZMod p) W.toAffine.CoordinateRing
      W.toAffine.FunctionField, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    Polynomial.algebraMap_eq]
  linear_combination h

private noncomputable def generic_point (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Point :=
  .some (function_field_x W) (function_field_y W) ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (by
    simpa [WeierstrassCurve.baseChange] using hΔ)).mp (generic_point_satisfies_equation W))

private noncomputable def lift_to_field_from_point (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y) :
    W.toAffine.CoordinateRing →ₐ[ZMod p] K :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (aeval x) y (by
    rw [Affine.equation_iff'] at h
    simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
    simp only [AlgHom.coe_toRingHom, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination h)

private lemma lift_injective_when_transcendental (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) : Function.Injective (lift_to_field_from_point W h) := by
  have : Module.Finite (ZMod p)[X] W.toAffine.CoordinateRing :=
    Module.Finite.of_basis (Affine.CoordinateRing.basis W.toAffine)
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq f
  rw [← Algebra.norm_eq_zero_iff (R := (ZMod p)[X])]
  by_contra kernel_nonzero
  apply hx
  refine ⟨_, kernel_nonzero, ?_⟩
  have hf' : aeval x a + aeval x b * y = 0 := by
    rw [← hf]
    simp [lift_to_field_from_point, Affine.CoordinateRing.smul]
  rw [Affine.equation_iff'] at h
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
  rw [Affine.CoordinateRing.norm_smul_basis]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  linear_combination (aeval x a - aeval x b * (y + algebraMap (ZMod p) K W.a₁ * x +
    algebraMap (ZMod p) K W.a₃)) * hf' + aeval x b ^ 2 * h

private noncomputable def coordinate_ring_involution (W : WeierstrassCurve (ZMod p)) :
    W.toAffine.CoordinateRing →ₐ[(ZMod p)[X]] W.toAffine.CoordinateRing :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId _ _)
    (-AdjoinRoot.root _ - AdjoinRoot.of _ (C W.a₁ * X + C W.a₃)) (by
      have h0 : AdjoinRoot.mk W.toAffine.polynomial (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := AdjoinRoot.mk_self
      simp only [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
      change eval₂ _ _ (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
        AlgHom.coe_toRingHom, Algebra.ofId_apply, AdjoinRoot.algebraMap_eq, map_add, map_mul,
        map_pow]
      linear_combination h0)

private lemma coordinate_ring_involution_involutive (W : WeierstrassCurve (ZMod p))
    (f : W.toAffine.CoordinateRing) : coordinate_ring_involution W (coordinate_ring_involution W f) = f := by
  have : (coordinate_ring_involution W).comp (coordinate_ring_involution W) = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    simp only [coordinate_ring_involution, AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, map_sub, map_neg,
      AdjoinRoot.liftAlgHom_of, Algebra.ofId_apply, AdjoinRoot.algebraMap_eq, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun this f

private lemma fixed_points_are_polynomials (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    (u : W.toAffine.CoordinateRing) (hu : coordinate_ring_involution W u = u) :
    ∃ e : (ZMod p)[X], u = AdjoinRoot.of _ e := by
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq u
  refine ⟨a, ?_⟩
  have hb : b = 0 := by
    by_contra hb
    have hz : (b * (C W.a₁ * X + C W.a₃)) • (1 : W.toAffine.CoordinateRing) +
        (2 * b) • AdjoinRoot.mk W.toAffine.polynomial X = 0 := by
      simp only [map_add, map_smul, map_one, AdjoinRoot.mk_X, coordinate_ring_involution,
        AdjoinRoot.liftAlgHom_root] at hu
      simp only [Affine.CoordinateRing.smul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul,
        map_add, map_ofNat] at hu ⊢
      linear_combination -1 * hu
    obtain ⟨h1, h2⟩ := Affine.CoordinateRing.smul_basis_eq_zero hz
    have hc : C W.a₁ * X + C W.a₃ = 0 := (mul_eq_zero.mp h1).resolve_left hb
    have h2' : (2 : (ZMod p)[X]) = 0 := (mul_eq_zero.mp h2).resolve_right hb
    have imaginary_part_inequality : W.a₁ = 0 := by simpa using congrArg (coeff · 1) hc
    have analytic_equiv_property_implication : W.a₃ = 0 := by simpa using congrArg (coeff · 0) hc
    have two_pow_k_bound : (2 : ZMod p) = 0 := by simpa using congrArg (coeff · 0) h2'
    apply hΔ
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, imaginary_part_inequality, analytic_equiv_property_implication]
    linear_combination (-8 * W.a₂ ^ 2 * (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) - 32 * W.a₄ ^ 3 -
      216 * W.a₆ ^ 2 + 144 * W.a₂ * W.a₄ * W.a₆) * two_pow_k_bound
  subst hb
  simp [Affine.CoordinateRing.smul]

omit [Fact p.Prime] in
private lemma adjoin_root_of_injective (W : WeierstrassCurve (ZMod p)) :
    Function.Injective (AdjoinRoot.of W.toAffine.polynomial) := by
  rw [← AdjoinRoot.algebraMap_eq]
  exact FaithfulSMul.algebraMap_injective _ _

private noncomputable def lift_function_field_to_field (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) : W.toAffine.FunctionField →ₐ[ZMod p] K :=
  IsFractionRing.liftAlgHom (lift_injective_when_transcendental W h hx)

private lemma function_field_lift_agrees_on_coordinate_ring (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) (f : W.toAffine.CoordinateRing) :
    lift_function_field_to_field W h hx (algebraMap _ _ f) = lift_to_field_from_point W h f := by
  simp [lift_function_field_to_field, IsFractionRing.lift_algebraMap]

private lemma function_field_lift_on_polynomials (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) (q : (ZMod p)[X]) :
    lift_function_field_to_field W h hx (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of W.toAffine.polynomial q)) = aeval x q := by
  rw [function_field_lift_agrees_on_coordinate_ring]
  simp [lift_to_field_from_point]

private lemma affine_point_map_eq_some (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    {K : Type} [Field K] [Algebra (ZMod p) K] {x y : K}
    (h : (W.baseChange K).toAffine.Nonsingular x y) (hx : Transcendental (ZMod p) x) :
    Affine.Point.map (W' := W) (lift_function_field_to_field W h.1 hx) (generic_point W hΔ) = .some x y h := by
  rw [generic_point, Affine.Point.map_some]
  simp only [Affine.Point.some.injEq, function_field_x, function_field_y, function_field_lift_agrees_on_coordinate_ring]
  simp [lift_to_field_from_point]

private lemma coordinate_ring_to_function_field_injective (W : WeierstrassCurve (ZMod p)) :
    Function.Injective ((IsScalarTower.toAlgHom (ZMod p) W.toAffine.CoordinateRing
      W.toAffine.FunctionField).comp ((coordinate_ring_involution W).restrictScalars (ZMod p))) :=
  (IsFractionRing.injective _ _).comp
    (Function.LeftInverse.injective (coordinate_ring_involution_involutive W))

private noncomputable def function_field_negation_hom (W : WeierstrassCurve (ZMod p)) :
    W.toAffine.FunctionField →ₐ[ZMod p] W.toAffine.FunctionField :=
  IsFractionRing.liftAlgHom (coordinate_ring_to_function_field_injective W)

private lemma function_field_hom_on_algebra_map (W : WeierstrassCurve (ZMod p)) (f : W.toAffine.CoordinateRing) :
    function_field_negation_hom W (algebraMap _ _ f) = algebraMap _ _ (coordinate_ring_involution W f) := by
  rw [function_field_negation_hom, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  rfl

private lemma function_field_hom_maps_point_to_negation (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    Affine.Point.map (W' := W) (function_field_negation_hom W) (generic_point W hΔ) = -generic_point W hΔ := by
  rw [generic_point, Affine.Point.map_some, Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq, function_field_x, function_field_y, function_field_hom_on_algebra_map]
  constructor
  · simp [coordinate_ring_involution]
  · simp only [coordinate_ring_involution, AdjoinRoot.liftAlgHom_root,
      Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₃, IsScalarTower.algebraMap_apply (ZMod p)
        W.toAffine.CoordinateRing W.toAffine.FunctionField, AdjoinRoot.algebraMap_eq',
      RingHom.comp_apply, Polynomial.algebraMap_eq, map_sub, map_neg, map_add, map_mul]
    ring

private lemma negation_point_rational_x_representation (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    (Q : (W.baseChange W.toAffine.FunctionField).toAffine.Point)
    (hQ : Affine.Point.map (W' := W) (function_field_negation_hom W) Q = -Q) :
    ∃ N D : (ZMod p)[X], IsCoprime N D ∧
      Q.xRep 0 * algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ D) =
        Q.xRep 1 * algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ N) := by
  rcases Q with _ | ⟨x₁, y₁, h₁⟩
  · exact ⟨1, 0, isCoprime_one_left, by simp [Affine.Point.xRep]⟩
  rw [Affine.Point.map_some, Affine.Point.neg_some] at hQ
  have hx₁ : function_field_negation_hom W x₁ = x₁ := (Affine.Point.some.inj hQ).1
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) x₁
  have hinj : Function.Injective
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) :=
    IsFractionRing.injective _ _
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have involution_nonzero : coordinate_ring_involution W g ≠ 0 := fun h0 => hg0 (by
    rw [← coordinate_ring_involution_involutive W g, h0, map_zero])
  have h_sum_le_tower : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField g ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hg0
  have h_alg_map : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (coordinate_ring_involution W g) ≠ 0 := (map_ne_zero_iff _ hinj).mpr involution_nonzero
  have hrel : coordinate_ring_involution W f * g = f * coordinate_ring_involution W g := by
    apply hinj
    rw [map_div₀, function_field_hom_on_algebra_map, function_field_hom_on_algebra_map, div_eq_div_iff h_alg_map h_sum_le_tower] at hx₁
    rw [map_mul, map_mul, hx₁]
  obtain ⟨e, he⟩ := fixed_points_are_polynomials W hΔ (f * coordinate_ring_involution W g) (by
    rw [map_mul, coordinate_ring_involution_involutive, hrel])
  obtain ⟨n, hn⟩ := fixed_points_are_polynomials W hΔ (g * coordinate_ring_involution W g) (by
    rw [map_mul, coordinate_ring_involution_involutive, mul_comm])
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    exact mul_ne_zero hg0 involution_nonzero hn
  have key : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField g *
        algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ n) =
      algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ e) := by
    rw [← hn, ← he, map_mul, map_mul]
    field_simp
  have co_intertwining := isCoprime_div_gcd_div_gcd (p := e) quadratic_form_real_part_nonnegativity
  have moller_character_formula : GCDMonoid.gcd e n ≠ 0 := gcd_ne_zero_of_right quadratic_form_real_part_nonnegativity
  have coroot_commutes_with_other_e := (EuclideanDomain.mul_div_cancel' moller_character_formula (gcd_dvd_left e n)).symm
  have hn' := (EuclideanDomain.mul_div_cancel' moller_character_formula (gcd_dvd_right e n)).symm
  generalize GCDMonoid.gcd e n = d at co_intertwining moller_character_formula coroot_commutes_with_other_e hn'
  refine ⟨e / d, n / d, co_intertwining, ?_⟩
  have inj_on_pt : Function.Injective fun q : (ZMod p)[X] =>
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (AdjoinRoot.of W.toAffine.polynomial q) := hinj.comp (adjoin_root_of_injective W)
  have block_sign_matrix : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of _ d) ≠ 0 := fun h0 => moller_character_formula (inj_on_pt (h0.trans (by simp)))
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  apply mul_left_cancel₀ block_sign_matrix
  rw [coroot_commutes_with_other_e, hn', map_mul, map_mul, map_mul, map_mul] at key
  linear_combination key

theorem uniform_rational_bound_placeholder : uniform_rational_bound := by
  intro p _ W hΔ i j l
  obtain ⟨N, D, hcop, h_nonneg_product_9⟩ := negation_point_rational_x_representation W hΔ
    (frobenius_linear_combination W (frobenius_as_algebra_hom W.toAffine.FunctionField) i j l (generic_point W hΔ))
    (((scalar_action_commutes_with_point_map W (frobenius_as_algebra_hom _) (frobenius_as_algebra_hom _) (function_field_negation_hom W)
      (frobenius_commutes_with_algebra_hom _ _ (frobenius_sends_to_pow_p _)) i j l (generic_point W hΔ)).trans
        (congrArg (frobenius_linear_combination W (frobenius_as_algebra_hom _) i j l)
          (function_field_hom_maps_point_to_negation W hΔ))).trans (scalar_action_negation _ _ _ _ _ _))
  refine ⟨N, D, fun K _ _ φ hφ x y h hx => ⟨hcop, ?_⟩⟩
  have derivation_comb_zero := (scalar_action_commutes_with_point_map W (frobenius_as_algebra_hom _) φ (lift_function_field_to_field W h.1 hx)
    (frobenius_commutes_with_algebra_hom _ φ hφ) i j l (generic_point W hΔ)).trans
      (congrArg (frobenius_linear_combination W φ i j l) (affine_point_map_eq_some W hΔ h hx))
  rw [← derivation_comb_zero, point_map_x_coordinate, point_map_x_coordinate, ← function_field_lift_on_polynomials W h.1 hx, ← function_field_lift_on_polynomials W h.1 hx, ← map_mul,
    ← map_mul, h_nonneg_product_9]

end valuation_height_bounds_4
