import Proofs.posdef_trace_closure

set_option autoImplicit false
noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem matrix_product_entry_bound_bilinear_form_shift_operator {A B : Matrix ι ι ℝ} {a b : ℝ} (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : ι) :
    |(A * B) i j| ≤ Fintype.card ι * (a * b) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (hA i l) (hB l j) (abs_nonneg _) ((abs_nonneg _).trans (hA i l)))).trans_eq (by simp))

theorem pos_semidef_entry_bound {A : Matrix ι ι ℝ} (h : A.PosSemidef) {a : ℝ} (ha : ∀ i, A i i ≤ a) (i j : ι) : |A i j| ≤ a := by
  have s : A j i = A i j := h.1.apply i j
  have p := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have q := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, one_mul] at p q
  rw [abs_le]
  constructor <;> linarith [ha i, ha j]

theorem rational_projection_onto_submodule {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {W : Submodule ℝ (ι → ℝ)} (map_aeval_2 : hermitian_complex_structure E J) (r : IsRat W)
    (st : ∀ x ∈ W, J *ᵥ x ∈ W) : ∃ P : Matrix ι ι ℚ, (∀ x, rational_to_real_matrix P *ᵥ x ∈ W) ∧ ∀ w ∈ W, ∀ x, sigma_ratio E w (x - rational_to_real_matrix P *ᵥ x) = 0 := by
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (ι → ℚ), ∀ x, x ∈ U ↔ (fun i => (x i : ℝ)) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft ι), fun _ => Iff.rfl⟩
  have o : ∀ v ∈ LinearMap.BilinForm.orthogonal (toBilin' (int_matrix_to_rat_bilinear_form_shift_operator E)) U, ∀ w ∈ W, sigma_ratio E w (fun i => (v i : ℝ)) = 0 := by
    refine fun v ratio_le_sum_cross w hw => (Submodule.span_le (p := LinearMap.ker
      ((toBilin' (E.map (Int.cast : ℤ → ℝ))).flip fun i => (v i : ℝ)))).2 ?_ (r hw) |> (toBilin'_apply' _ _ _).symm.trans
    rintro _ ⟨h, a, rfl⟩
    have : toBilin' (int_matrix_to_rat_bilinear_form_shift_operator E) _ v = 0 := ratio_le_sum_cross (fun i => a i) ((hU _).2 (by simp only [Rat.cast_intCast]; exact h))
    change toBilin' _ _ _ = 0
    simp only [toBilin'_apply, int_matrix_to_rat_bilinear_form_shift_operator, evaluate_over_D, map_apply] at this ⊢
    exact_mod_cast this
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (int_matrix_to_rat_bilinear_form_shift_operator E)) (W := U) fun x y h => by
      rw [toBilin'_apply'] at h ⊢
      rw [dotProduct_mulVec, ← mulVec_transpose, show (int_matrix_to_rat_bilinear_form_shift_operator E)ᵀ = int_matrix_to_rat_bilinear_form_shift_operator Eᵀ from rfl, map_aeval_2.perm_congr_left_right, int_to_rat_matrix_neg, neg_mulVec,
        dotProduct_comm, dotProduct_neg, h, neg_zero]).2 (Submodule.disjoint_def.2 fun x hx h => by
      by_contra x0
      exact (map_aeval_2.pos _ fun e => x0 (funext fun i => by exact_mod_cast (show (x i : ℝ) = 0 from congrFun e i))).ne'
        (o x h _ (st _ ((hU x).1 hx))))
  choose u hu v ratio_le_sum_cross e using fun j => Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := Pi.single j 1)))
  have m : ∀ (u : ι → ι → ℚ) x, rational_to_real_matrix (of u)ᵀ *ᵥ x = ∑ j, x j • fun i => (u j i : ℝ) := fun u x => by
    ext i
    simp [rational_to_real_matrix, mulVec, dotProduct, mul_comm]
  refine ⟨(of u)ᵀ, fun x => m u x ▸ W.sum_mem fun j _ => W.smul_mem _ ((hU _).1 (hu j)), fun w hw x => ?_⟩
  have : (of u)ᵀ + (of v)ᵀ = 1 := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp [one_apply, Pi.single_apply])
  rw [show x - rational_to_real_matrix (of u)ᵀ *ᵥ x = rational_to_real_matrix (of v)ᵀ *ᵥ x by
    rw [sub_eq_iff_eq_add', ← add_mulVec, ← show rational_to_real_matrix _ = rational_to_real_matrix _ + rational_to_real_matrix _ from map_add rat_matrix_to_real_matrix _ _, this,
      show rational_to_real_matrix 1 = 1 from map_one rat_matrix_to_real_matrix, one_mulVec], m, sigma_ratio, mulVec_sum, dotProduct_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [mulVec_smul, dotProduct_smul, ← sigma_ratio, o _ (ratio_le_sum_cross j) w hw, smul_zero]

theorem exp_split_pi_i_16 : weighted_finsupp_sum_def := by
  refine fun ι _ _ => ⟨Fintype.card ι ^ 3 + 2, fun E J W X map_aeval_2 hE left_kernel_of_one_minus_eps r st => ?_⟩
  obtain ⟨P, p1, p2⟩ := rational_projection_onto_submodule map_aeval_2 r st
  obtain ⟨f1, f2⟩ := map_aeval_2.eval_2
  have fix : ∀ x ∈ W, rational_to_real_matrix P *ᵥ x = x := fun x hx => by
    by_contra h
    exact (map_aeval_2.pos _ (sub_ne_zero.2 (Ne.symm h))).ne' (p2 _ (st _ (sub_mem hx (p1 x))) x)
  have o : ∀ x y, sigma_ratio E x y = x ⬝ᵥ rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) *ᵥ y := fun x y => by
    rw [sigma_ratio]
    congr 2
  have sk : (rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E))ᵀ = -rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) := (congrArg (fun x => rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator x)) map_aeval_2.perm_congr_left_right).trans (map_neg (rat_matrix_to_real_matrix.comp int_matrix_to_rat_matrix_bilinear_form_shift_operator) E)
  have sq : rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) * rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) = -1 := by
    rw [← coe_matrix_mul, ← int_to_rat_matrix_mul, hE.1]
    exact (map_neg (rat_matrix_to_real_matrix.comp int_matrix_to_rat_matrix_bilinear_form_shift_operator) 1).trans (congrArg _ (map_one _))
  have b : ∀ i j, |rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) i j| ≤ 1 := fun i j => by
    simp only [rational_to_real_matrix, int_matrix_to_rat_bilinear_form_shift_operator, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 i j
  refine ⟨P, p1, fix, ?_⟩
  change _ ∧ J * rational_to_real_matrix P = rational_to_real_matrix P * J ∧ ∀ i j, |rational_to_real_matrix P i j| ≤ _
  simp only [o] at p2 ⊢
  generalize rational_to_real_matrix (int_matrix_to_rat_bilinear_form_shift_operator E) = e at *
  generalize rational_to_real_matrix P = p at *
  have a1 : pᵀ * e = pᵀ * e * p := toBilin'.injective (LinearMap.ext₂ fun x y => by
    have := p2 _ (p1 x) y
    rwa [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_sub, dotProduct_sub, mulVec_mulVec, sub_eq_zero,
      ← toBilin'_apply', ← toBilin'_apply'] at this)
  have a2 : pᵀ * e = e * p := by
    have := congrArg transpose a1
    simp only [transpose_mul, transpose_transpose, sk, neg_mul, mul_neg, neg_inj, ← mul_assoc] at this
    exact a1.trans this.symm
  have a3 : p * (J * p) = J * p := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fix _ (st _ (p1 _))]
  have a_le_t_minus_invR_times_J_with_Q : J * p = p * J := by
    have := congrArg (fun x => e * (xᵀ * e)) a3
    simp only [transpose_mul, mul_assoc, a2] at this
    simp only [← mul_assoc Jᵀ, f1, neg_mul, mul_neg, ← mul_assoc pᵀ, mul_assoc e J, a2] at this
    simp only [← mul_assoc e, sq, neg_mul, one_mul, neg_neg] at this
    exact a3.symm.trans this
  refine ⟨fun x y => by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a2], a_le_t_minus_invR_times_J_with_Q, fun i j => ?_⟩
  have pp : p * p = p := ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, fix _ (p1 _)]
  rw [f1] at f2
  have iterated_double_bound_ackermann_five : pᵀ * -(e * J) = -(e * J) * p := by rw [mul_neg, ← mul_assoc, a2, mul_assoc, ← a_le_t_minus_invR_times_J_with_Q, neg_mul, mul_assoc]
  have s1 := f2.posSemidef.conjTranspose_mul_mul_same p
  have s2 := f2.posSemidef.conjTranspose_mul_mul_same (1 - p)
  rw [conjTranspose_eq_transpose_of_trivial] at s1 s2
  rw [iterated_double_bound_ackermann_five, mul_assoc, pp] at s1
  rw [transpose_sub, transpose_one, sub_mul, iterated_double_bound_ackermann_five, one_mul, mul_sub, mul_one, sub_mul, mul_assoc _ p, pp, sub_self,
    sub_zero] at s2
  have := matrix_product_entry_bound_bilinear_form_shift_operator (matrix_product_entry_bound_bilinear_form_shift_operator left_kernel_of_one_minus_eps b) (pos_semidef_entry_bound s1 fun l => (sub_nonneg.1 s2.diag_nonneg).trans
    ((neg_le_abs _).trans (matrix_product_entry_bound_bilinear_form_shift_operator b left_kernel_of_one_minus_eps l l))) i j
  rw [neg_mul, mul_neg, mul_assoc, mul_assoc, ← mul_assoc e, sq, neg_one_mul, mul_neg, neg_neg, ← mul_assoc, map_aeval_2.sq,
    neg_one_mul, Matrix.neg_apply, abs_neg] at this
  have zero_not_in_domain_I := (abs_nonneg _).trans (left_kernel_of_one_minus_eps i j)
  refine this.trans (le_of_eq_of_le (b := (Fintype.card ι ^ 3 : ℕ) * X ^ 2) (by push_cast; ring) ?_)
  rw [pow_add]
  exact mul_le_mul (nat_le_pow_of_two_le_bilinear_form_shift_operator (by linarith) _) (by gcongr; linarith) (by positivity) (by positivity)

end bilinear_form_shift_operator
