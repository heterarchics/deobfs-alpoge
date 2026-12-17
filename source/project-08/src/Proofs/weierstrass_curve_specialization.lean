module
public import Proofs.supersingular_weierstrass_curve

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open valuation_height_bounds_4 WeierstrassCurve Matrix

namespace weierstrass_curve_neg_x_iy

open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K]

abbrev weierstrass_curve_base_change (K : Type) [Field K] [Algebra ℚ K] : WeierstrassCurve K :=
  weierstrass_curve_example.baseChange K

@[simp] lemma weierstrass_curve_a1_zero : (weierstrass_curve_base_change K).a₁ = 0 := by
  simp [weierstrass_curve_base_change, weierstrass_curve_example, WeierstrassCurve.baseChange]

@[simp] lemma weierstrass_curve_a2_zero : (weierstrass_curve_base_change K).a₂ = 0 := by
  simp [weierstrass_curve_base_change, weierstrass_curve_example, WeierstrassCurve.baseChange]

@[simp] lemma weierstrass_curve_a3_zero : (weierstrass_curve_base_change K).a₃ = 0 := by
  simp [weierstrass_curve_base_change, weierstrass_curve_example, WeierstrassCurve.baseChange]

@[simp] lemma weierstrass_curve_a4_neg_one : (weierstrass_curve_base_change K).a₄ = -1 := by
  simp [weierstrass_curve_base_change, weierstrass_curve_example, WeierstrassCurve.baseChange]

@[simp] lemma weierstrass_curve_a6_zero : (weierstrass_curve_base_change K).a₆ = 0 := by
  simp [weierstrass_curve_base_change, weierstrass_curve_example, WeierstrassCurve.baseChange]

lemma nonsingular_neg_mul_i {i : K} (hi : i ^ 2 = -1) {x y : K}
    (h : (weierstrass_curve_base_change K).toAffine.Nonsingular x y) :
    (weierstrass_curve_base_change K).toAffine.Nonsingular (-x) (i * y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [weierstrass_curve_a1_zero, weierstrass_curve_a2_zero, weierstrass_curve_a3_zero, weierstrass_curve_a4_neg_one,
    weierstrass_curve_a6_zero] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linear_combination y ^ 2 * hi - h1, ?_⟩
  rcases h2 with h2 | h2
  · left
    intro hc
    exact h2 (by linear_combination hc)
  · right
    intro hc
    exact h2 (by linear_combination (-i) * hc + 2 * y * hi)

def neg_x_iy_map {i : K} (hi : i ^ 2 = -1) :
    (weierstrass_curve_base_change K).toAffine.Point → (weierstrass_curve_base_change K).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (i * y) (nonsingular_neg_mul_i hi h)

lemma slope_neg_x_iy {i : K} (hi : i ^ 2 = -1) (x₁ x₂ y₁ y₂ : K) :
    (weierstrass_curve_base_change K).toAffine.slope (-x₁) (-x₂) (i * y₁) (i * y₂) =
      -i * (weierstrass_curve_base_change K).toAffine.slope x₁ x₂ y₁ y₂ := by
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  unfold Affine.slope
  simp only [Affine.negY, weierstrass_curve_a1_zero, weierstrass_curve_a2_zero, weierstrass_curve_a3_zero,
    weierstrass_curve_a4_neg_one, neg_inj, zero_mul, sub_zero, mul_zero]
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = -y₂
    · simp [hx, hy]
    · have hy' : i * y₁ ≠ -(i * y₂) := by
        intro hc
        exact hy (by simpa [← mul_neg, kernel_preservation_bounded_height_polynomials_and_eigenform_exi] using hc)
      simp only [hx, ite_true, hy, hy', ite_false]
      rw [show i * y₁ - -(i * y₁) = i * (y₁ - -y₁) by ring]
      by_cases h0 : y₁ - -y₁ = 0
      · simp [h0]
      · field_simp
        rw [hi]
        ring
  · have hx' : -x₁ - -x₂ ≠ 0 := by
      intro hc
      exact hx (by linear_combination -hc)
    have hx'' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    simp only [hx, ite_false]
    field_simp
    ring


lemma neg_x_iy_additive {i : K} (hi : i ^ 2 = -1) (P Q : (weierstrass_curve_base_change K).toAffine.Point) :
    neg_x_iy_map hi (P + Q) = neg_x_iy_map hi P + neg_x_iy_map hi Q := by
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = (weierstrass_curve_base_change K).toAffine.negY x₂ y₂
  · have hxy' : -x₁ = -x₂ ∧ i * y₁ = (weierstrass_curve_base_change K).toAffine.negY (-x₂) (i * y₂) := by
      simp only [Affine.negY, weierstrass_curve_a1_zero, weierstrass_curve_a3_zero] at hxy ⊢
      exact ⟨by rw [hxy.1], by rw [hxy.2]; ring⟩
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact (Affine.Point.add_of_Y_eq hxy'.1 hxy'.2).symm
  · have hxy' : ¬(-x₁ = -x₂ ∧ i * y₁ = (weierstrass_curve_base_change K).toAffine.negY (-x₂) (i * y₂)) := by
      simp only [Affine.negY, weierstrass_curve_a1_zero, weierstrass_curve_a3_zero] at hxy ⊢
      rintro ⟨h1, h2⟩
      exact hxy ⟨neg_inj.mp h1, mul_left_cancel₀ kernel_preservation_bounded_height_polynomials_and_eigenform_exi (by linear_combination h2)⟩
    rw [Affine.Point.add_some hxy]
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, slope_neg_x_iy hi]
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, weierstrass_curve_a1_zero,
      weierstrass_curve_a2_zero, weierstrass_curve_a3_zero]
    constructor
    · linear_combination (-(weierstrass_curve_base_change K).toAffine.slope x₁ x₂ y₁ y₂ ^ 2) * hi
    · linear_combination (-(i * (weierstrass_curve_base_change K).toAffine.slope x₁ x₂ y₁ y₂ ^ 3)) * hi

noncomputable def neg_x_iy_add_hom {i : K} (hi : i ^ 2 = -1) :
    (weierstrass_curve_base_change K).toAffine.Point →+ (weierstrass_curve_base_change K).toAffine.Point :=
  AddMonoidHom.mk' (neg_x_iy_map hi) (neg_x_iy_additive hi)

lemma neg_x_iy_involutive {i : K} (hi : i ^ 2 = -1) (P : (weierstrass_curve_base_change K).toAffine.Point) :
    neg_x_iy_map hi (neg_x_iy_map hi P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, weierstrass_curve_a1_zero, weierstrass_curve_a3_zero]
    exact ⟨neg_neg x, by linear_combination y * hi⟩

lemma neg_x_iy_neg_i_relation {i : K} (hi : i ^ 2 = -1) (hi' : (-i) ^ 2 = -1)
    (P : (weierstrass_curve_base_change K).toAffine.Point) : neg_x_iy_map hi' P = -neg_x_iy_map hi P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, weierstrass_curve_a1_zero, weierstrass_curve_a3_zero]
    exact ⟨trivial, by ring⟩

lemma neg_x_iy_well_defined {i j : K} (hi : i ^ 2 = -1) (hj : j ^ 2 = -1) (hij : i = j)
    (P : (weierstrass_curve_base_change K).toAffine.Point) : neg_x_iy_map hi P = neg_x_iy_map hj P := by
  subst hij
  rfl

lemma galois_preserves_sqrt_neg_one {i : AlgebraicClosure ℚ} (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hi : i ^ 2 = -1) : σ i ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

lemma galois_commutes_neg_x_iy (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) {i : AlgebraicClosure ℚ}
    (hi : i ^ 2 = -1) (P : weierstrass_points_algebraic_closure weierstrass_curve_example) :
    galois_action_on_weierstrass_points weierstrass_curve_example σ (neg_x_iy_map hi P) =
      neg_x_iy_map (galois_preserves_sqrt_neg_one σ hi) (galois_action_on_weierstrass_points weierstrass_curve_example σ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨map_neg _ _, map_mul _ _ _⟩

lemma galois_neg_x_iy_scalar (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : ∃ s : ℤˣ, ∀ P : weierstrass_points_algebraic_closure weierstrass_curve_example,
      galois_action_on_weierstrass_points weierstrass_curve_example σ (neg_x_iy_map hi P) =
        (s : ℤ) • neg_x_iy_map hi (galois_action_on_weierstrass_points weierstrass_curve_example σ P) := by
  have h : (σ i - i) * (σ i + i) = 0 := by linear_combination galois_preserves_sqrt_neg_one σ hi - hi
  rcases mul_eq_zero.mp h with h | h
  · refine ⟨1, fun P => ?_⟩
    rw [galois_commutes_neg_x_iy, neg_x_iy_well_defined _ hi (sub_eq_zero.mp h), Units.val_one, one_zsmul]
  · refine ⟨-1, fun P => ?_⟩
    rw [galois_commutes_neg_x_iy, neg_x_iy_well_defined _ (by rw [neg_sq, hi]) (eq_neg_of_add_eq_zero_left h),
      neg_x_iy_neg_i_relation hi, Units.val_neg, Units.val_one, neg_one_zsmul]

variable {p : ℕ} [Fact p.Prime]

lemma add_hom_zmod_smul {A : Type} [AddCommGroup A] (e : (Fin 2 → ZMod p) →+ A) (c : ZMod p)
    (v : Fin 2 → ZMod p) : e (c • v) = c.val • e v := by
  rw [← map_nsmul]
  congr 1
  ext k
  simp [nsmul_eq_mul]

lemma exists_preimage_under_endo {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure weierstrass_curve_example}
    (he : full_p_torsion_embedding weierstrass_curve_example p e)
    (f : weierstrass_points_algebraic_closure weierstrass_curve_example →+ weierstrass_points_algebraic_closure weierstrass_curve_example) (a : Fin 2 → ZMod p) :
    ∃ b, e b = f (e a) := by
  have hpa : p • a = 0 := by
    ext k
    simp [nsmul_eq_mul]
  exact AddMonoidHom.mem_range.mp (he.2 _ (by rw [← map_nsmul, ← map_nsmul, hpa, map_zero, map_zero]))

noncomputable def induced_matrix {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure weierstrass_curve_example}
    (he : full_p_torsion_embedding weierstrass_curve_example p e)
    (f : weierstrass_points_algebraic_closure weierstrass_curve_example →+ weierstrass_points_algebraic_closure weierstrass_curve_example) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun k => (exists_preimage_under_endo he f (Pi.single k 1)).choose

lemma matrix_rep_correct {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure weierstrass_curve_example}
    (he : full_p_torsion_embedding weierstrass_curve_example p e)
    (f : weierstrass_points_algebraic_closure weierstrass_curve_example →+ weierstrass_points_algebraic_closure weierstrass_curve_example) (a : Fin 2 → ZMod p) :
    e (a ᵥ* induced_matrix he f) = f (e a) := by
  have ha : a = a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have left_kernel_of_one_minus_eps : a ᵥ* induced_matrix he f = a 0 • induced_matrix he f 0 + a 1 • induced_matrix he f 1 := by
    ext k
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  have height_bound_bilinear : ∀ k, e (induced_matrix he f k) = f (e (Pi.single k 1)) :=
    fun k => (exists_preimage_under_endo he f (Pi.single k 1)).choose_spec
  rw [show f (e a) = f (e (a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1)) by rw [← ha], left_kernel_of_one_minus_eps,
    map_add, add_hom_zmod_smul, add_hom_zmod_smul, height_bound_bilinear, height_bound_bilinear, map_add, add_hom_zmod_smul, add_hom_zmod_smul,
    map_add, map_nsmul, map_nsmul]

lemma matrix_rep_neg_x_iy_squared {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure weierstrass_curve_example}
    (he : full_p_torsion_embedding weierstrass_curve_example p e) {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) :
    induced_matrix he (neg_x_iy_add_hom hi) * induced_matrix he (neg_x_iy_add_hom hi) = -1 := by
  have key : ∀ a, a ᵥ* (induced_matrix he (neg_x_iy_add_hom hi) * induced_matrix he (neg_x_iy_add_hom hi)) = -a := by
    intro a
    apply he.1
    rw [← vecMul_vecMul, matrix_rep_correct, matrix_rep_correct, map_neg]
    exact neg_x_iy_involutive hi _
  ext k l
  have hk := congrFun (key (Pi.single k 1)) l
  rw [single_one_vecMul] at hk
  fin_cases k <;> fin_cases l <;> simpa using hk

lemma matrix_square_neg_one_implies_property {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (left_kernel_of_one_minus_eps : J * J = -1)
    (hp : p % 4 = 3) : trace_zero_nonsingular_det J := by
  have hsq : ∀ t : ZMod p, t ^ 2 + 1 ≠ 0 := by
    intro t ht
    exact (ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)) ⟨t, by linear_combination -ht⟩
  have h_val_bound_9 := congrFun (congrFun left_kernel_of_one_minus_eps 0) 0
  have height_zero_one_bound := congrFun (congrFun left_kernel_of_one_minus_eps 0) 1
  have eval_sum_result := congrFun (congrFun left_kernel_of_one_minus_eps 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h_val_bound_9 height_zero_one_bound eval_sum_result
  have pred_trace : J 0 0 + J 1 1 = 0 := by
    by_contra kernel_nonzero
    have hb : J 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination height_zero_one_bound : J 0 1 * (J 0 0 + J 1 1) = 0)).resolve_right kernel_nonzero
    have hc : J 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination eval_sum_result : J 1 0 * (J 0 0 + J 1 1) = 0)).resolve_right kernel_nonzero
    exact hsq (J 0 0) (by rw [hb] at h_val_bound_9; linear_combination h_val_bound_9)
  refine ⟨by rw [trace_fin_two]; exact pred_trace, fun t ht => hsq t ?_⟩
  rw [det_fin_two] at ht
  linear_combination ht + h_val_bound_9 - J 0 0 * pred_trace

lemma additive_map_extends_to_sqrt_neg_one (hp : p % 4 = 3)
    {e : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure weierstrass_curve_example} (he : full_p_torsion_embedding weierstrass_curve_example p e)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : supersingular_reduction_condition weierstrass_curve_example p := by
  refine ⟨e, induced_matrix he (neg_x_iy_add_hom hi), he,
    matrix_square_neg_one_implies_property (matrix_rep_neg_x_iy_squared he hi) hp, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := galois_neg_x_iy_scalar σ hi
  refine ⟨s, fun a b hab => ?_⟩
  rw [matrix_rep_correct, matrix_rep_correct]
  change galois_action_on_weierstrass_points _ σ (neg_x_iy_map hi (e a)) = _ • neg_x_iy_map hi (e b)
  rw [hs, hab]

end weierstrass_curve_neg_x_iy

theorem conjecture_implies_primes_3mod4 : p_torsion_implies_primes_3mod4_supersingular := by
  intro hT p hp nonneg_eight_m0
  have : Fact p.Prime := ⟨hp⟩
  have hΔ : weierstrass_curve_example.Δ ≠ 0 := by
    norm_num [weierstrass_curve_example, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨e, he, -⟩ := hT ℚ weierstrass_curve_example p hΔ (by omega)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  exact weierstrass_curve_neg_x_iy.additive_map_extends_to_sqrt_neg_one nonneg_eight_m0 he hi

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
