import Mathlib
import Proofs.period_matrix_transforms
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex

variable {g : ℕ}

private abbrev tau_real_part (τ : valuation_ring_structure g) : Matrix (Fin g) (Fin g) ℝ := τ.map re
private abbrev tau_imag_part (τ : valuation_ring_structure g) : Matrix (Fin g) (Fin g) ℝ := τ.map im

private lemma tau_block_decomposition (τ : valuation_ring_structure g) : cast_to_complex τ = fromBlocks (tau_real_part τ * (tau_imag_part τ)⁻¹)
    (-(tau_imag_part τ + tau_real_part τ * (tau_imag_part τ)⁻¹ * tau_real_part τ)) (tau_imag_part τ)⁻¹
    (-((tau_imag_part τ)⁻¹ * tau_real_part τ)) := rfl

private lemma imag_part_det_is_unit {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : IsUnit (tau_imag_part τ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit

private lemma symm_parts_symm {τ : valuation_ring_structure g} (h : τ.IsSymm) : (tau_real_part τ).IsSymm ∧ (tau_imag_part τ).IsSymm :=
  ⟨h.map _, h.map _⟩

private lemma tau_scalar_squared_eq_neg_one {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : cast_to_complex τ * cast_to_complex τ = -1 := by
  have hu := imag_part_det_is_unit h
  have h1 : tau_imag_part τ * (tau_imag_part τ)⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (tau_imag_part τ)⁻¹ * tau_imag_part τ = 1 := nonsing_inv_mul _ hu
  have h_coeff_eq_13 (M : Matrix (Fin g) (Fin g) ℝ) : tau_imag_part τ * ((tau_imag_part τ)⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' (M : Matrix (Fin g) (Fin g) ℝ) : (tau_imag_part τ)⁻¹ * (tau_imag_part τ * M) = M := by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [tau_block_decomposition, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, neg_zero]
  congr 1
  · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, h1]
    abel
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      h_coeff_eq_13, h2, Matrix.mul_one, neg_neg]
    abel
  · simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h2, neg_neg]
    abel

private lemma tau_scalar_is_imaginary_unit {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : subring_second_projection_condition (cast_to_complex τ) := by
  obtain ⟨hx, hy⟩ := symm_parts_symm h.1
  have hw : ((tau_imag_part τ)⁻¹)ᵀ = (tau_imag_part τ)⁻¹ := by rw [transpose_nonsing_inv, hy.eq]
  rw [subring_second_projection_condition, tau_block_decomposition, fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add, ← fromBlocks_zero]
  simp only [transpose_mul, transpose_add, transpose_neg, hw, hx.eq, hy.eq, Matrix.mul_assoc,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul]
  congr 1 <;> abel

private lemma tau_matrix_decomposition {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : neg_j_times_tau τ =
    (fromBlocks 1 (-tau_real_part τ) 0 1)ᵀ * fromBlocks (tau_imag_part τ)⁻¹ 0 0 (tau_imag_part τ) *
      fromBlocks 1 (-tau_real_part τ) 0 1 := by
  obtain ⟨hx, -⟩ := symm_parts_symm h.1
  rw [neg_j_times_tau, tau_block_decomposition, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_neg]
  simp only [transpose_one, transpose_zero, transpose_neg, hx.eq, Matrix.mul_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, neg_neg, neg_zero]
  congr 1
  abel

private lemma block_diag_posdef_matrix_quadratic_form_bounds {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.fromBlocks (by simp) hD.1, fun v ratio_le_sum_cross => ?_⟩
  have hv' : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! hc
    exact ratio_le_sum_cross (funext fun i => by
      cases i with
      | inl i => exact congrFun hc.1 i
      | inr i => exact congrFun hc.2 i)
  have key : star v ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
    rw [fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [key]
  rcases hv' with hv' | hv'
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hv')
      (hD.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hD.dotProduct_mulVec_pos hv')

private lemma tau_matrix_posdef {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : (neg_j_times_tau τ).PosDef := by
  have hP : IsUnit (fromBlocks (1 : Matrix (Fin g) (Fin g) ℝ) (-tau_real_part τ) 0
      (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnit_one
  rw [tau_matrix_decomposition h, ← conjTranspose_eq_transpose_of_trivial]
  exact (block_diag_posdef_matrix_quadratic_form_bounds h.2.inv h.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hP)

private lemma tau_matrix_det_one {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) : (neg_j_times_tau τ).det = 1 := by
  rw [tau_matrix_decomposition h, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_one, det_nonsing_inv_mul_det _ (imag_part_det_is_unit h), mul_one, one_mul, mul_one]

private lemma membership_equiv_block_eq (τ : valuation_ring_structure g) (A : real_matrix g ℝ) :
    is_eigenvalue_condition τ A ↔
      A * fromBlocks (tau_imag_part τ) (tau_real_part τ) 0 1 = fromBlocks (tau_real_part τ) (-tau_imag_part τ) 1 0 := by
  have hasFDeriv_re_of_hasDerivAt : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map re = A * M.map re :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.re_sum]
  have hasFDeriv_im_of_hasDerivAt : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map im = A * M.map im :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.im_sum]
  have group_morphism_eq_of_hom_eq : ∀ {k : Type} (M N : Matrix (Fin g ⊕ Fin g) k ℂ),
      M = N ↔ M.map re = N.map re ∧ M.map im = N.map im := fun M N => by
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
    ext i j
    exact Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have from_rows_map_eq : (fromRows τ (1 : valuation_ring_structure g)).map re = fromRows (tau_real_part τ) 1 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have map_from_rows_eq : (fromRows τ (1 : valuation_ring_structure g)).map im = fromRows (tau_imag_part τ) 0 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hK : fromBlocks (tau_imag_part τ) (tau_real_part τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (tau_imag_part τ) 0) (fromRows (tau_real_part τ) 1) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hR : fromBlocks (tau_real_part τ) (-tau_imag_part τ) 1 (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (tau_real_part τ) 1) (-fromRows (tau_imag_part τ) 0) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  have h_map_eq_neg : (I • fromRows τ (1 : valuation_ring_structure g)).map re = -(fromRows τ (1 : valuation_ring_structure g)).map im := by
    ext i j; simp
  have h_map_eq_3 : (I • fromRows τ (1 : valuation_ring_structure g)).map im = (fromRows τ (1 : valuation_ring_structure g)).map re := by
    ext i j; simp
  rw [is_eigenvalue_condition, group_morphism_eq_of_hom_eq, hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt, h_map_eq_neg, h_map_eq_3, from_rows_map_eq, map_from_rows_eq, hK, hR, mul_fromCols, fromCols_inj.eq_iff]
  exact and_comm

private lemma tau_scalar_satisfies_block_eq {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) :
    cast_to_complex τ * fromBlocks (tau_imag_part τ) (tau_real_part τ) 0 1 =
      fromBlocks (tau_real_part τ) (-tau_imag_part τ) 1 0 := by
  have h2 : (tau_imag_part τ)⁻¹ * tau_imag_part τ = 1 := nonsing_inv_mul _ (imag_part_det_is_unit h)
  rw [tau_block_decomposition, fromBlocks_multiply]
  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.mul_zero, add_zero, h2]
  congr 1 <;> abel

private lemma membership_iff_eq_tau_scalar {τ : valuation_ring_structure g} (h : τ ∈ symm_implies g) (A : real_matrix g ℝ) : is_eigenvalue_condition τ A ↔ A = cast_to_complex τ := by
  have hK : IsUnit (fromBlocks (tau_imag_part τ) (tau_real_part τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact imag_part_det_is_unit h
  rw [membership_equiv_block_eq, ← tau_scalar_satisfies_block_eq h]
  exact ⟨fun hA => hK.mul_left_injective hA, fun hA => hA ▸ rfl⟩

private lemma tau_scalar_injective : Set.InjOn cast_to_complex (symm_implies g) := by
  intro τ₁ h₁ τ₂ h₂ he
  rw [tau_block_decomposition, tau_block_decomposition, fromBlocks_inj] at he
  obtain ⟨hA, -, hC, -⟩ := he
  have hasFDeriv_im_of_hasDerivAt : tau_imag_part τ₁ = tau_imag_part τ₂ := by
    rw [← nonsing_inv_nonsing_inv _ (imag_part_det_is_unit h₁), hC,
      nonsing_inv_nonsing_inv _ (imag_part_det_is_unit h₂)]
  have hasFDeriv_re_of_hasDerivAt : tau_real_part τ₁ = tau_real_part τ₂ := by
    have e1 : tau_real_part τ₁ = tau_real_part τ₁ * (tau_imag_part τ₁)⁻¹ * tau_imag_part τ₁ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (imag_part_det_is_unit h₁), Matrix.mul_one]
    have e2 : tau_real_part τ₂ = tau_real_part τ₂ * (tau_imag_part τ₂)⁻¹ * tau_imag_part τ₂ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (imag_part_det_is_unit h₂), Matrix.mul_one]
    rw [e1, e2, hA, hasFDeriv_im_of_hasDerivAt]
  ext i j
  exact Complex.ext (congrFun (congrFun hasFDeriv_re_of_hasDerivAt i) j) (congrFun (congrFun hasFDeriv_im_of_hasDerivAt i) j)

private lemma tau_scalar_continuous : ContinuousOn cast_to_complex (symm_implies g) := by
  have hasFDeriv_re_of_hasDerivAt : Continuous (tau_real_part : valuation_ring_structure g → _) := continuous_id.matrix_map continuous_re
  have hasFDeriv_im_of_hasDerivAt : Continuous (tau_imag_part : valuation_ring_structure g → _) := continuous_id.matrix_map continuous_im
  have hinv : ContinuousOn (fun τ : valuation_ring_structure g => (tau_imag_part τ)⁻¹) (symm_implies g) := by
    have det_bound_divisibility : ContinuousOn (fun τ : valuation_ring_structure g => ((tau_imag_part τ).det)⁻¹) (symm_implies g) :=
      (hasFDeriv_im_of_hasDerivAt.matrix_det.continuousOn).inv₀ fun τ h => (imag_part_det_is_unit h).ne_zero
    have := det_bound_divisibility.smul (hasFDeriv_im_of_hasDerivAt.matrix_adjugate.continuousOn)
    refine this.congr fun τ _ => ?_
    show (τ.map im)⁻¹ = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [continuousOn_iff_continuous_domRestrict] at hinv ⊢
  have continuous_dom_restrict : Continuous ((symm_implies g).domRestrict (tau_real_part : valuation_ring_structure g → _)) :=
    hasFDeriv_re_of_hasDerivAt.comp continuous_subtype_val
  have continuous_dom_restrict_2 : Continuous ((symm_implies g).domRestrict (tau_imag_part : valuation_ring_structure g → _)) :=
    hasFDeriv_im_of_hasDerivAt.comp continuous_subtype_val
  show Continuous fun τ : symm_implies g => fromBlocks (tau_real_part τ.1 * (tau_imag_part τ.1)⁻¹)
    (-(tau_imag_part τ.1 + tau_real_part τ.1 * (tau_imag_part τ.1)⁻¹ * tau_real_part τ.1)) (tau_imag_part τ.1)⁻¹
    (-((tau_imag_part τ.1)⁻¹ * tau_real_part τ.1))
  exact Continuous.matrix_fromBlocks (continuous_dom_restrict.matrix_mul hinv)
    ((continuous_dom_restrict_2.add ((continuous_dom_restrict.matrix_mul hinv).matrix_mul continuous_dom_restrict)).neg) hinv (hinv.matrix_mul continuous_dom_restrict).neg

private lemma tau_set_nonempty : (symm_implies g).Nonempty := by
  refine ⟨I • (1 : valuation_ring_structure g), (isSymm_one (α := ℂ)).smul I, ?_⟩
  have : (I • (1 : valuation_ring_structure g)).map im = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [this]
  exact PosDef.one

theorem period_domain_axiom_holds_matrix_quadratic_form_bounds : inverse_sq_list := fun _ =>
  ⟨fun _ h => ⟨tau_scalar_squared_eq_neg_one h, tau_scalar_is_imaginary_unit h, tau_matrix_posdef h, tau_matrix_det_one h, membership_iff_eq_tau_scalar h⟩,
    tau_scalar_injective, tau_scalar_continuous, tau_set_nonempty⟩

end matrix_quadratic_form_bounds
