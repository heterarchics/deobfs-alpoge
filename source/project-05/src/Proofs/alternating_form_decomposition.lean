import Proofs.polarization_integrality

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

private theorem alternating_form_rank_increase (alt : Eᵀ = -E) (h0 : E ≠ 0) : ∃ a b : κ → ℤ,
    Module.finrank ℝ (LinearMap.ker (E.map ((↑) : ℤ → ℝ)).mulVecLin) + 2 ≤
      Module.finrank ℝ (LinearMap.ker ((E - (vecMulVec a b - vecMulVec b a)).map ((↑) : ℤ →
        ℝ)).mulVecLin) := by
  obtain ⟨x, z, hz⟩ : ∃ x z, E x z ≠ 0 := by
    by_contra! h
    exact h0 (Matrix.ext h)
  have al : ∀ u v, E v u = -E u v := fun u v => congrFun₂ alt u v
  have off_diag_param : E x x = 0 := by linarith [al x x]
  obtain ⟨y, hy⟩ := Finset.gcd_eq_sum_mul Finset.univ (E x)
  choose a ha using fun v => Finset.gcd_dvd (f := E x) (Finset.mem_univ v)
  generalize Finset.univ.gcd (E x) = d at hy ha
  have d0 : d ≠ 0 := fun h => hz (by rw [ha, h, zero_mul])
  have embed_single_coord : a x = 0 := (mul_eq_zero.1 ((ha x).symm.trans off_diag_param)).resolve_left d0
  have ay : a ⬝ᵥ y = 1 := mul_left_cancel₀ d0 (by
    rw [mul_one, dotProduct, Finset.mul_sum]
    exact (hy.trans (Finset.sum_congr rfl fun v _ => by rw [ha, mul_assoc])).symm)
  let b : κ → ℤ := y ᵥ* E
  have hb : E *ᵥ y = -b := by rw [← neg_neg E, ← alt, neg_mulVec, mulVec_transpose]
  have dot_product_zero : b ⬝ᵥ y = 0 := by
    have : b ⬝ᵥ y = y ⬝ᵥ E *ᵥ y := (dotProduct_mulVec _ _ _).symm
    rw [hb, dotProduct_neg, dotProduct_comm y] at this
    linarith
  have bounded_function_finset : b x = -d := by
    have := congrFun hb x
    rw [Pi.neg_apply, mulVec, dotProduct, ← hy] at this
    linarith
  refine ⟨a, b, ?_⟩
  set E' : Matrix κ κ ℤ := E - (vecMulVec a b - vecMulVec b a)
  have act : ∀ w : κ → ℝ, E'.map (↑) *ᵥ w = E.map (↑) *ᵥ w -
      ((((↑) ∘ b) ⬝ᵥ w) • ((↑) ∘ a) - (((↑) ∘ a) ⬝ᵥ w) • ((↑) ∘ b)) := fun w => by
    ext u
    simp only [E', mulVec, dotProduct, map_apply, Matrix.sub_apply, vecMulVec_apply, Pi.sub_apply,
      Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by push_cast; ring
  let W := LinearMap.ker (E'.map ((↑) : ℤ → ℝ)).mulVecLin ⊓
    LinearMap.ker (dotProductBilin ℝ ℝ (((↑) : ℤ → ℝ) ∘ a))
  have l1 : LinearMap.ker (E.map ((↑) : ℤ → ℝ)).mulVecLin < W := by
    refine lt_of_le_of_ne (fun w hw => ?_) fun e => ?_
    · have hw : E.map ((↑) : ℤ → ℝ) *ᵥ w = 0 := hw
      have h1 : (((↑) : ℤ → ℝ) ∘ a) ⬝ᵥ w = 0 := mul_left_cancel₀ (Int.cast_ne_zero.2 d0) (by
        simpa [mulVec, dotProduct, ha, Finset.mul_sum, mul_assoc] using congrFun hw x)
      have h2 : (((↑) : ℤ → ℝ) ∘ b) ⬝ᵥ w = 0 := by
        have : ((↑) : ℤ → ℝ) ∘ b = ((↑) ∘ y) ᵥ* E.map (↑) := by
          ext v; simp [b, vecMul, dotProduct]
        rw [this, ← dotProduct_mulVec, hw, dotProduct_zero]
      exact ⟨by simp [act, hw, h1, h2], h1⟩
    · have : Pi.single x 1 ∈ W := ⟨funext fun u => by simp [act, embed_single_coord, bounded_function_finset, al x u, ha], by simp [embed_single_coord]⟩
      have := congrFun (LinearMap.mem_ker.1 (e ▸ this)) z
      simp [al x z, hz] at this
  have q_times_H1_times_exp_le_H1_pi : W < LinearMap.ker (E'.map ((↑) : ℤ → ℝ)).mulVecLin := by
    have c1 : (((↑) : ℤ → ℝ) ∘ a) ⬝ᵥ (↑) ∘ y = 1 := by
      simpa [dotProduct] using congrArg ((↑) : ℤ → ℝ) ay
    have c2 : (((↑) : ℤ → ℝ) ∘ b) ⬝ᵥ (↑) ∘ y = 0 := by
      simpa [dotProduct] using congrArg ((↑) : ℤ → ℝ) dot_product_zero
    have matrix_divisibility_implies_subspace_preservation : E.map ((↑) : ℤ → ℝ) *ᵥ (↑) ∘ y = -(↑) ∘ b := funext fun u => by
      simpa [mulVec, dotProduct] using congrArg ((↑) : ℤ → ℝ) (congrFun hb u)
    refine lt_of_le_of_ne inf_le_left fun e => ?_
    have : (↑) ∘ y ∈ W := e ▸ LinearMap.mem_ker.2 (by simp [act, c1, c2, matrix_divisibility_implies_subspace_preservation])
    exact one_ne_zero (c1.symm.trans this.2)
  exact (Nat.succ_le_succ (Submodule.finrank_lt_finrank_of_lt l1)).trans
    (Submodule.finrank_lt_finrank_of_lt q_times_H1_times_exp_le_H1_pi)

private theorem alternating_form_decomposition_matrix_quadratic_forms_3 (alt : Eᵀ = -E)
    (h : Fintype.card κ ≤ Module.finrank ℝ (LinearMap.ker (E.map ((↑) : ℤ → ℝ)).mulVecLin) + 2 *
      g) :
    ∃ A B : Matrix (Fin g) κ ℤ, ∀ u v, E u v = ∑ i, (A i u * B i v - B i u * A i v) := by
  induction g generalizing E with
  | zero =>
    have top := Submodule.eq_top_of_finrank_eq (S := LinearMap.ker (E.map ((↑) : ℤ → ℝ)).mulVecLin)
      (le_antisymm (Submodule.finrank_le _) (by simpa using h))
    refine ⟨0, 0, fun u v => ?_⟩
    have : E.map ((↑) : ℤ → ℝ) *ᵥ Pi.single v 1 = 0 := LinearMap.mem_ker.1 (top ▸ Submodule.mem_top)
    simpa using congrFun this u
  | succ g ih =>
    rcases eq_or_ne E 0 with rfl | h0
    · exact ⟨0, 0, by simp⟩
    obtain ⟨a, b, hab⟩ := alternating_form_rank_increase alt h0
    obtain ⟨A, B, hAB⟩ := ih (E := E - (vecMulVec a b - vecMulVec b a))
      (by rw [transpose_sub, transpose_sub, transpose_vecMulVec, transpose_vecMulVec, alt]; abel)
        (by omega)
    refine ⟨vecCons a A, vecCons b B, fun u v => ?_⟩
    rw [Fin.sum_univ_succ]
    change _ = a u * b v - b u * a v + ∑ i, (A i u * B i v - B i u * A i v)
    simp only [← hAB, Matrix.sub_apply, vecMulVec_apply]
    ring

private theorem exists_int_matrix_factorization (alt : Eᵀ = -E) (h : Fintype.card κ ≤ 2 * g) :
    ∃ C : Matrix (Fin g ⊕ Fin g) κ ℤ, Cᵀ * -J (Fin g) ℤ * C = E := by
  obtain ⟨A, B, hAB⟩ := alternating_form_decomposition_matrix_quadratic_forms_3 alt (h.trans (Nat.le_add_left _ _))
  refine ⟨fromRows A B, ?_⟩
  rw [transpose_fromRows, J, fromBlocks_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  ext u v
  simp [hAB, mul_apply, sub_eq_neg_add, Finset.sum_add_distrib]

private theorem matrix_map_mul_commutes_matrix_quadratic_forms_3 {α β γ : Type} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).map ((↑) : ℝ → ℂ) = A.map Complex.ofReal * B.map Complex.ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)

omit [DecidableEq κ] in
private theorem block_diag_posdef_matrix_quadratic_forms_2 {A D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  refine .of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hD.1) fun x hx => ?_
  have h1 := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have h2 := hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  have e : star x ⬝ᵥ fromBlocks A 0 0 D *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
    simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [e]
  by_cases h : x ∘ Sum.inl = 0
  · refine add_pos_of_nonneg_of_pos h1 (hD.dotProduct_mulVec_pos fun h' => hx (funext ?_))
    rintro (i | i)
    exacts [congrFun h i, congrFun h' i]
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h) h2

private noncomputable def complex_matrix_to_real_linear (P : Matrix (Fin g) κ ℂ) : (κ → ℝ) →ₗ[ℝ] (Fin g → ℂ) :=
  P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft κ

private theorem complex_structure_property.imaginary_unit_property {P : Matrix (Fin g) κ ℂ} (h : complex_structure_property P j) : j * j = -1 := by
  have e : P * (j * j).map Complex.ofReal = P * (-1 : Matrix κ κ ℝ).map Complex.ofReal := by
    rw [matrix_map_mul_commutes_matrix_quadratic_forms_3, ← Matrix.mul_assoc, h.1, Matrix.smul_mul, h.1, smul_smul, Complex.I_mul_I,
      Matrix.map_neg _ Complex.ofReal_neg, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
    simp
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => (j * j) u v) (a₂ := fun u => (-1 : Matrix κ κ ℝ) u v)
    (funext fun i => congrFun₂ e i v)) u

private theorem polarization_decomposition_matrix_quadratic_forms_2 {P : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ} {j : Matrix _ _ ℝ}
    (h : P * j.map Complex.ofReal = Complex.I • P) (sq : j * j = -1)
      (pos : (jᵀ * -J (Fin g) ℝ).PosDef) :
    ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, valid_kahler_potential Ω ∧ N * extend_matrix_with_unit_column Ω = P := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, j = fromBlocks A B C D :=
    ⟨_, _, _, _, j.fromBlocks_toBlocks.symm⟩
  obtain ⟨M, N, rfl⟩ : ∃ M N, P = fromCols M N := ⟨_, _, P.fromCols_toCols.symm⟩
  rw [fromBlocks_transpose, J, fromBlocks_neg, fromBlocks_multiply] at pos
  have hB : B.PosDef := by
    have := (pos.submatrix Sum.inr_injective).transpose
    convert this using 1
    ext a b; simp
  have hD : D = -Aᵀ := by
    ext a b
    have := congrFun₂ pos.1 (.inl a) (.inr b)
    simp at this ⊢
    linarith
  have hBs : Bᵀ = B := hB.1
  have u : IsUnit B.det := (isUnit_iff_isUnit_det _).1 hB.isUnit
  rw [fromBlocks_multiply] at sq
  have hAB : A * B + B * D = 0 := by
    ext a b
    simpa using congrFun₂ sq (.inl a) (.inr b)
  have sym : (D * B⁻¹)ᵀ = D * B⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, hBs, hD, transpose_neg, transpose_transpose]
    rw [hD, Matrix.mul_neg, add_neg_eq_zero] at hAB
    calc B⁻¹ * -A = -(B⁻¹ * (A * B) * B⁻¹) := by
          rw [Matrix.mul_neg, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      _ = _ := by rw [hAB, nonsing_inv_mul_cancel_left _ _ u, Matrix.neg_mul]
  rw [fromBlocks_map, fromCols_mul_fromBlocks] at h
  have h2 : M * B.map Complex.ofReal + N * D.map Complex.ofReal = Complex.I • N := by
    ext a b
    simpa using congrFun₂ h a (.inr b)
  refine ⟨Complex.I • (B⁻¹).map Complex.ofReal - (D * B⁻¹).map Complex.ofReal, N, ⟨?_, ?_⟩, ?_⟩
  · rw [IsSymm, transpose_sub, transpose_smul, ← transpose_map, ← transpose_map, sym,
      transpose_nonsing_inv, hBs]
  · convert hB.inv using 1
    ext a b; simp
  · rw [mul_fromCols, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.smul_mul, ← h2,
      Matrix.add_mul,
      matrix_map_mul_commutes_matrix_quadratic_forms_3, Matrix.mul_assoc M, ← matrix_map_mul_commutes_matrix_quadratic_forms_3 B, mul_nonsing_inv _ u,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one, Matrix.mul_assoc,
        add_sub_cancel_right]

theorem exists_polarization_decomposition {Ω : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω) :
    ∃ j, complex_structure_property (extend_matrix_with_unit_column Ω) j ∧ valid_polarization_structure j (-J (Fin g) ℤ) := by
  obtain ⟨X, Y, rfl⟩ :
    ∃ X Y : Matrix (Fin g) (Fin g) ℝ, Ω = X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal :=
    ⟨Ω.map Complex.re, Ω.map Complex.im, by ext a b; simp [mul_comm Complex.I]⟩
  have hY : Y.PosDef := by
    convert h.2 using 1
    ext a b; simp
  have hX : Xᵀ = X := by
    ext a b
    simpa using congrArg Complex.re (congrFun₂ h.1 a b)
  have h_im_symm : Yᵀ = Y := hY.1
  have u : IsUnit Y.det := (isUnit_iff_isUnit_det _).1 hY.isUnit
  have one : (1 : Matrix (Fin g) (Fin g) ℝ).map ((↑) : ℝ → ℂ) = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have c : Y.map ((↑) : ℝ → ℂ) * (Y⁻¹).map Complex.ofReal = 1 := by
    rw [← matrix_map_mul_commutes_matrix_quadratic_forms_3, mul_nonsing_inv _ u, one]
  have almost_everywhere_main_result : complex_structure_property (extend_matrix_with_unit_column (X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal))
      (fromBlocks (Y⁻¹ * X) Y⁻¹ (-(Y + X * Y⁻¹ * X)) (-(X * Y⁻¹))) := by
    constructor
    · rw [fromBlocks_map, fromCols_mul_fromBlocks]
      simp only [Matrix.map_neg _ Complex.ofReal_neg, Matrix.map_add _ Complex.ofReal_add,
        matrix_map_mul_commutes_matrix_quadratic_forms_3,
        Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_assoc, c]
      ext a (b | b)
      · simp [mul_add, ← mul_assoc]
        ring
      · simp
    · obtain ⟨L, hL⟩ := h.hermitian_positive_definite_diagonalization
      convert L.bijective.comp (Equiv.sumArrowEquivProdArrow _ _ ℝ).bijective using 1
      ext x a
      simp [hL, shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct, Fintype.sum_sum_type, one_apply,
        Equiv.sumArrowEquivProdArrow]
  refine ⟨_, almost_everywhere_main_result, almost_everywhere_main_result.imaginary_unit_property, by rw [transpose_neg, J_transpose], ?_, ?_⟩
  · have := (block_diag_posdef_matrix_quadratic_forms_2 hY hY.inv).conjTranspose_mul_mul_same (B := fromBlocks 1 0 X 1)
      (mulVec_injective_of_isUnit (by simp [isUnit_iff_isUnit_det]))
    convert this using 1
    rw [Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), J, fromBlocks_neg, fromBlocks_transpose,
        conjTranspose_eq_transpose_of_trivial,
      fromBlocks_transpose]
    simp [fromBlocks_multiply, transpose_nonsing_inv, hX, h_im_symm, Matrix.mul_assoc]
  · rw [det_neg]
    exact (isUnit_one.neg.pow _).mul (isUnit_det_J _ _)

theorem decompose_matrix_via_polarization {P : Matrix (Fin g) κ ℂ} (h : complex_structure_property P j) (alt : Eᵀ = -E)
    (pos : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ), valid_kahler_potential Ω ∧
      N.det ≠ 0 ∧
      N * (extend_matrix_with_unit_column Ω * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E := by
  have card : Fintype.card κ = 2 * g := by
    simpa [Module.finrank_pi_fintype,
      mul_comm] using (LinearEquiv.ofBijective (complex_matrix_to_real_linear P) h.2).finrank_eq
  obtain ⟨C, hC⟩ := exists_int_matrix_factorization alt card.le
  have hC' : (C.map ((↑) : ℤ → ℝ))ᵀ * -J (Fin g) ℝ * C.map ((↑) : ℤ → ℝ) = E.map ((↑) : ℤ → ℝ) := by
    rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
    ext u v
    simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul,
      Int.cast_neg,
      eq_intCast]
  have u : IsUnit (E.map ((↑) : ℤ → ℝ)).det := by
    have := (isUnit_iff_isUnit_det _).1 pos.isUnit
    rw [det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨C', l⟩ : ∃ C' : Matrix κ (Fin g ⊕ Fin g) ℝ, C' * C.map ((↑) : ℤ → ℝ) = 1 :=
    ⟨(E.map ((↑) : ℤ → ℝ))⁻¹ * ((C.map ((↑) : ℤ → ℝ))ᵀ * -J (Fin g) ℝ), by
      rw [Matrix.mul_assoc, hC', nonsing_inv_mul _ u]⟩
  have r : C.map ((↑) : ℤ → ℝ) * C' = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ (by simp [card, two_mul])).1 l
  have one : (1 : Matrix κ κ ℝ).map ((↑) : ℝ → ℂ) = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  obtain ⟨Ω, N, sym_implies, hN⟩ :=
    polarization_decomposition_matrix_quadratic_forms_2 (P := P * C'.map Complex.ofReal) (j := C.map ((↑) : ℤ → ℝ) * j * C')
    (by rw [Matrix.mul_assoc, ← matrix_map_mul_commutes_matrix_quadratic_forms_3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l,
      Matrix.one_mul,
      matrix_map_mul_commutes_matrix_quadratic_forms_3, ← Matrix.mul_assoc, h.1, Matrix.smul_mul])
    (by rw [Matrix.mul_assoc _ C', ← Matrix.mul_assoc C', ← Matrix.mul_assoc C', l, Matrix.one_mul,
      Matrix.mul_assoc,
      ← Matrix.mul_assoc j, h.imaginary_unit_property, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, r])
    (by
      have := pos.conjTranspose_mul_mul_same (B := C') (Function.LeftInverse.injective
        (g := (C.map ((↑) : ℤ → ℝ)).mulVec) fun x => by rw [mulVec_mulVec, r, one_mulVec])
      convert this using 1
      simp only [← hC', conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc, r,
        Matrix.mul_one])
  have e : N * (extend_matrix_with_unit_column Ω * C.map ((↑) : ℤ → ℂ)) = P := by
    rw [← Matrix.mul_assoc, hN, show C.map ((↑) : ℤ → ℂ) = (C.map ((↑) : ℤ →
      ℝ)).map Complex.ofReal by ext; simp,
      Matrix.mul_assoc, ← matrix_map_mul_commutes_matrix_quadratic_forms_3, l, one, Matrix.mul_one]
  refine ⟨Ω, N, C, sym_implies, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun w =>
    ?_)).ne_zero, e, hC⟩
  obtain ⟨x, hx⟩ := h.2.2 w
  exact ⟨(extend_matrix_with_unit_column Ω * C.map ((↑) : ℤ → ℂ)) *ᵥ fun i => (x i : ℂ), by
    rw [mulVec_mulVec, e]; exact hx⟩

end matrix_quadratic_forms

end

namespace matrix_quadratic_forms

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

theorem idempotent_factorization_matrix_quadratic_forms (he : e * e = e) :
    ∃ (r : ℕ) (A : Matrix (Fin r) κ ℤ) (B : Matrix κ (Fin r) ℤ), B * A = e ∧ A * B = 1 := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ κ) (LinearMap.range e.mulVecLin)
  let a : (κ → ℤ) →ₗ[ℤ] (Fin r → ℤ) := b.equivFun.toLinearMap ∘ₗ e.mulVecLin.rangeRestrict
  let c : (Fin r → ℤ) →ₗ[ℤ] (κ → ℤ) :=
    (LinearMap.range e.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨r, LinearMap.toMatrix' a, LinearMap.toMatrix' c, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : c ∘ₗ a = Matrix.toLin' e := by
      refine LinearMap.ext fun x => ?_
      simp [a, c, Matrix.toLin'_apply]
    rw [this, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    have : e.mulVecLin.rangeRestrict (c x) = b.equivFun.symm x := by
      obtain ⟨y, hy⟩ := (b.equivFun.symm x).2
      refine Subtype.ext ?_
      change e *ᵥ (b.equivFun.symm x).1 = _
      rw [← hy, mulVecLin_apply, mulVec_mulVec, he]
    change b.equivFun (e.mulVecLin.rangeRestrict (c x)) = x
    rw [this, LinearEquiv.apply_symm_apply]

theorem lattice_membership_via_integer_combination {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ lattice_from_matrix_cols Ω ↔ ∃ m : Fin g ⊕ Fin g → ℤ, extend_matrix_with_unit_column Ω *ᵥ (fun i => (m i : ℂ)) = z := Iff.rfl

omit [DecidableEq κ] in
theorem complex_structure_property.relation_descend {P : Matrix (Fin g) κ ℂ} (p : complex_structure_property P j) {ι : Type} {X Y : Matrix κ ι ℝ}
    (h : P * X.map ((↑) : ℝ → ℂ) = P * Y.map ((↑) : ℝ → ℂ)) : X = Y := by
  ext a b
  refine congrFun (p.2.1 (a₁ := fun i => X i b) (a₂ := fun i => Y i b) ?_) a
  funext c
  exact congrFun (congrFun h c) b

theorem complex_structure_property.special_index_squares_to_negative_one {P : Matrix (Fin g) κ ℂ} (p : complex_structure_property P j) : j * j = -1 := by
  refine p.relation_descend ?_
  have h1 : (j * j).map ((↑) : ℝ → ℂ) = j.map ((↑) : ℝ → ℂ) * j.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have h2 : (-1 : Matrix κ κ ℝ).map ((↑) : ℝ → ℂ) = -1 := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [h1, h2, ← Matrix.mul_assoc, p.1, Matrix.smul_mul, p.1, smul_smul]
  simp

theorem countable_lattice_fixed_point_is_identity {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g → ℂ)).Countable)
    {T : Matrix (Fin g) (Fin g) ℂ} (h : ∀ z, T *ᵥ z - z ∈ Λ) : T = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun z => ?_
  by_contra hz
  rw [one_mulVec, ← sub_eq_zero] at hz
  have inj : Function.Injective fun s : ℂ => s • (T *ᵥ z - z) := smul_left_injective ℂ hz
  have : (Set.univ : Set ℂ).Countable := by
    refine (c.preimage_of_injOn (f := fun s : ℂ => s • (T *ᵥ z - z)) inj.injOn).mono fun s _ => ?_
    have := h (s • z)
    rwa [mulVec_smul, ← smul_sub] at this
  exact not_countable_complex this

theorem countable_lattice_implies_identity {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g →
    ℂ)).Countable)
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (H : ∀ z, Q *ᵥ M *ᵥ z - z ∈ Λ) :
      Q * M = 1 :=
  countable_lattice_fixed_point_is_identity c fun z => mulVec_mulVec z Q M ▸ H z

section section_name_46
variable {α β γ : Type} [Fintype β]

theorem integer_matrix_map_commutes_with_mul (R : Type) [Ring R] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
    (X * Y).map ((↑) : ℤ → R) = X.map ((↑) : ℤ → R) * Y.map ((↑) : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem real_matrix_map_commutes_with_mul (X : Matrix α β ℝ) (Y : Matrix β γ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype β] in
theorem int_to_complex_map_composition (X : Matrix α β ℤ) :
    (X.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = X.map (↑) := by
  ext; simp

private theorem int_matrix_vec_mul_commutes_with_coe (X : Matrix α β ℤ) (x : β → ℝ) :
    X.map ((↑) : ℤ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := by
  ext; simp [mulVec, dotProduct]

theorem integer_matrix_vec_mul_commutes_with_ring_map (R : Type) [Ring R] (X : Matrix α β ℤ) (x : β → ℤ) :
    X.map ((↑) : ℤ → R) *ᵥ ((↑) ∘ x) = (↑) ∘ (X *ᵥ x) := by
  ext; simp [mulVec, dotProduct]

end section_name_46

theorem complex_structure_property.polarization_gives_lattice_property {P : Matrix (Fin g) κ ℂ} {Λ : AddSubgroup (Fin g →
    ℂ)} (p : complex_structure_property P j)
    (alt : Eᵀ = -E) (pos : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) (energy_vector : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ,
      P *ᵥ ((↑) ∘ m) = z)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    lattice_scaling_property Λ k := by
  obtain ⟨Ω, M, C, sym_implies, hM, hP, hE⟩ := decompose_matrix_via_polarization p alt pos
  have inj : Function.Injective M.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hM))
  refine ⟨Ω, M, sym_implies, hM, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨m, hm⟩ := (energy_vector _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, integer_matrix_vec_mul_commutes_with_ring_map] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := lattice_membership_via_integer_combination.1 hz
    obtain ⟨x, hx⟩ := p.2.2 (M *ᵥ extend_matrix_with_unit_column Ω *ᵥ fun i => (m i : ℂ))
    obtain ⟨j', p', -⟩ := exists_polarization_decomposition sym_implies
    have hx' : P *ᵥ (fun i => (x i : ℂ)) = M *ᵥ extend_matrix_with_unit_column Ω *ᵥ fun i => (m i : ℂ) := hx
    have hC : C.map ((↑) : ℤ → ℝ) *ᵥ x = (↑) ∘ m := by
      rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, int_matrix_vec_mul_commutes_with_coe] at hx'
      refine p'.2.1 ?_
      simpa using inj hx'
    obtain ⟨w, hw⟩ := ker x ((Cᵀ * -J (Fin g) ℤ) *ᵥ m) (by
      rw [← hE, integer_matrix_map_commutes_with_mul, ← mulVec_mulVec x, hC, integer_matrix_vec_mul_commutes_with_ring_map])
    refine (energy_vector _).2 ⟨w, ?_⟩
    rw [← hx', ← mulVec_smul]
    congr 1
    funext i
    have := congrFun hw i
    simp only [Pi.smul_apply, nsmul_eq_mul, Function.comp_apply] at this ⊢
    exact_mod_cast this.symm

theorem complex_structure_property.invariant_subspace_intertwining {Ω T : Matrix (Fin g) (Fin g) ℂ} {j}
    (p : complex_structure_property (extend_matrix_with_unit_column Ω) j)
    (hT : ∀ z ∈ lattice_from_matrix_cols Ω, T *ᵥ z ∈ lattice_from_matrix_cols Ω) :
    ∃ e ∈ integer_centralizer_subring j, extend_matrix_with_unit_column Ω * e.map ((↑) : ℤ → ℂ) = T * extend_matrix_with_unit_column Ω := by
  choose m hm using fun a => lattice_membership_via_integer_combination.1 (hT _ (lattice_membership_via_integer_combination.2 ⟨Pi.single a 1, rfl⟩))
  have he : extend_matrix_with_unit_column Ω * (Matrix.of fun a b => m b a).map ((↑) : ℤ →
    ℂ) = T * extend_matrix_with_unit_column Ω := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  generalize (Matrix.of fun a b => m b a) = e at he
  refine ⟨e, Subring.mem_comap.2 (Subring.mem_centralizer_iff.2 fun x hx => ?_), he⟩
  obtain rfl : j = x := hx.symm
  change j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j
  refine p.relation_descend ?_
  rw [real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul, int_to_complex_map_composition, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    he, p.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

theorem pos_semidef_to_pos_def (sq : j * j = -1) (k₀ : k ≠ 0) (posSemidef_2 : (jᵀ * E.map ((↑) : ℤ →
    ℝ)).PosSemidef)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
  refine posSemidef_2.posDef_iff_isUnit.2 (IsUnit.mul ?_ (mulVec_injective_iff_isUnit.1 ?_))
  · rw [isUnit_transpose]
    exact isUnit_of_mul_isUnit_left (sq ▸ isUnit_one.neg)
  · refine (injective_iff_map_eq_zero (E.map ((↑) : ℤ → ℝ)).mulVecLin).2 fun x hx => ?_
    funext i
    by_contra hi
    have hi' : x i ≠ 0 := hi
    have k' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    obtain ⟨z, hz⟩ := ker ((2 * k * x i)⁻¹ • x) 0 (by
      rw [mulVec_smul, ← mulVecLin_apply, hx]; ext; simp)
    have h := congrFun hz i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Function.comp_apply] at h
    have : (1 : ℝ) = 2 * z i := by rw [← h]; field_simp
    have : (1 : ℤ) = 2 * z i := by exact_mod_cast this
    omega

theorem lattice_property_via_intertwining {h : ℕ} {Λ : AddSubgroup (Fin g →
    ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (n_count : Q * M = 1)
    (hQ : ∀ z ∈ lattice_from_matrix_cols Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ lattice_from_matrix_cols Ω) {j}
    (p : complex_structure_property (extend_matrix_with_unit_column Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ integer_centralizer_subring j, e * e = e → skew_symmetric_integrality_property j e k) : lattice_scaling_property Λ k := by
  obtain ⟨e, partial_diag_product, he⟩ := p.invariant_subspace_intertwining (T := M * Q) fun z hz => by
    rw [← mulVec_mulVec]; exact (hM _).1 (hQ z hz)
  set P := extend_matrix_with_unit_column Ω with hP
  have h_minimal_poly : Q * P * e.map ((↑) : ℤ → ℂ) = Q * P := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, n_count, Matrix.one_mul]
  have idem : e * e = e := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.relation_descend ?_)
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rw [int_to_complex_map_composition, int_to_complex_map_composition, integer_matrix_map_commutes_with_mul, ← Matrix.mul_assoc, he,
      Matrix.mul_assoc M,
      Matrix.mul_assoc M, h_minimal_poly]
  obtain ⟨G, alt, valuation_le_power_local_embedding_approximation, posSemidef_2, ker⟩ := all e partial_diag_product idem
  obtain ⟨r, A, B, integral_element_in_integral_closure_valuation_integral_closure, AB⟩ := idempotent_factorization_matrix_quadratic_forms idem
  have eB : e * B = B := by rw [← integral_element_in_integral_closure_valuation_integral_closure, Matrix.mul_assoc, AB, Matrix.mul_one]
  have gb_result : eᵀ * G = G := by
    have := congrArg transpose valuation_le_power_local_embedding_approximation
    rwa [transpose_mul, alt, Matrix.mul_neg, neg_inj] at this
  have matrix_product_eq_id : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← integer_matrix_map_commutes_with_mul, AB, Matrix.map_one _ Int.cast_zero Int.cast_one,
      one_mulVec]
  have e_map_mul_eq : ∀ x : Fin r → ℝ, e.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = B.map ((↑) : ℤ →
    ℝ) *ᵥ x :=
    fun x => by rw [mulVec_mulVec, ← integer_matrix_map_commutes_with_mul, eB]
  have h_map_eq_5 : ∀ (x : Fin r → ℝ) (y : _ → ℤ), G.map (↑) *ᵥ B.map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => by
    obtain ⟨z, hz⟩ := ker _ y hy
    refine ⟨A *ᵥ z, ?_⟩
    rw [← integer_matrix_vec_mul_commutes_with_ring_map, ← hz, e_map_mul_eq, mulVec_smul, matrix_product_eq_id]
  have almost_everywhere_main_result : complex_structure_property (Q * P * B.map ((↑) : ℤ → ℂ)) (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ →
    ℝ)) := by
    refine ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · rw [real_matrix_map_commutes_with_mul, real_matrix_map_commutes_with_mul, int_to_complex_map_composition, int_to_complex_map_composition,
        ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Q * P), ← integer_matrix_map_commutes_with_mul, integral_element_in_integral_closure_valuation_integral_closure, h_minimal_poly, Matrix.mul_assoc Q,
          p.1,
        Matrix.mul_smul, Matrix.smul_mul]
    · have key : ∀ x : Fin r → ℝ, M *ᵥ (Q * P * B.map ((↑) : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) =
          P *ᵥ fun i => ((B.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := fun x => by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc,
          ← integer_matrix_map_commutes_with_mul, eB,
          ← mulVec_mulVec, int_matrix_vec_mul_commutes_with_coe]
      have := congrArg (M *ᵥ ·) hxy
      simp only [key] at this
      rw [← matrix_product_eq_id x, ← matrix_product_eq_id y, p.2.1 this]
    · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
      refine ⟨A.map ((↑) : ℤ → ℝ) *ᵥ y, ?_⟩
      have hy' : P *ᵥ (fun i => (y i : ℂ)) = M *ᵥ z := hy
      change _ *ᵥ (fun i => ((A.map ((↑) : ℤ → ℝ) *ᵥ y) i : ℂ)) = z
      rw [← int_matrix_vec_mul_commutes_with_coe, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← integer_matrix_map_commutes_with_mul,
        integral_element_in_integral_closure_valuation_integral_closure, h_minimal_poly,
        ← mulVec_mulVec, hy', mulVec_mulVec, n_count, one_mulVec]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, integral_element_in_integral_closure_valuation_integral_closure, gb_result]
  have h_matrix_vector_eq : ∀ (x : Fin r → ℝ) (y : Fin r → ℤ), (Bᵀ * G * B).map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => h_map_eq_5 x (Aᵀ *ᵥ y) (by
    rw [mulVec_mulVec, ← integer_matrix_map_commutes_with_mul, ← AE, integer_matrix_map_commutes_with_mul, ← mulVec_mulVec x, hy,
      integer_matrix_vec_mul_commutes_with_ring_map])
  refine almost_everywhere_main_result.polarization_gives_lattice_property (E := Bᵀ * G * B) ?_ (pos_semidef_to_pos_def almost_everywhere_main_result.special_index_squares_to_negative_one k₀ ?_ h_matrix_vector_eq)
    (fun z => ?_) h_matrix_vector_eq
  · rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  · have := posSemidef_2.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A),
      ← integer_matrix_map_commutes_with_mul, AE,
      integer_matrix_map_commutes_with_mul, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := lattice_membership_via_integer_combination.1 ((hM z).1 hz)
      refine ⟨A *ᵥ m, ?_⟩
      rw [← integer_matrix_vec_mul_commutes_with_ring_map, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← integer_matrix_map_commutes_with_mul,
        integral_element_in_integral_closure_valuation_integral_closure, h_minimal_poly,
        ← mulVec_mulVec]
      exact (congrArg (Q *ᵥ ·) hm).trans (by simp only [mulVec_mulVec, n_count, one_mulVec])
    · rintro ⟨m, rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, integer_matrix_vec_mul_commutes_with_ring_map]
      exact hQ _ (lattice_membership_via_integer_combination.2 ⟨_, rfl⟩)

theorem lattice_bijection_property.polarization_gives_lattice_property {h : ℕ} {Λ : AddSubgroup (Fin g →
    ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    (f : lattice_bijection_property Λ Ω) {j} (p : complex_structure_property (extend_matrix_with_unit_column Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ integer_centralizer_subring j, e * e = e → skew_symmetric_integrality_property j e k) : lattice_scaling_property Λ k := by
  obtain ⟨-, M, Q, n_count, hQ, hM⟩ := f
  exact lattice_property_via_intertwining n_count hQ hM p k₀ all

end matrix_quadratic_forms
