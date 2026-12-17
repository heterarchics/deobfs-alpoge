import Proofs.rational_matrix_clearable

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix matrix_quadratic_form_bounds
open theta_series_lie_algebra.lie_algebra_height_and_submodule (extract_witness_from_existential_bounded_field_degree_framework)
variable {ι k : Type} [Fintype ι] [Fintype k] [DecidableEq k]

theorem antisymmetric_matrix_adjugate {G : Matrix k k ℤ} (h : Gᵀ = -G) :
    ∃ K, K * G = G.det ^ 2 • (1 : Matrix k k ℤ) ∧ G * K = G.det ^ 2 • (1 : Matrix k k ℤ) ∧ Kᵀ = -K := by
  have t : (G * G.adjugate)ᵀ * G.adjugate = (G.det • 1)ᵀ * G.adjugate := by rw [mul_adjugate]
  rw [transpose_mul, h, mul_neg, neg_mul, mul_assoc, mul_adjugate, transpose_smul, transpose_one,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at t
  exact ⟨G.det • G.adjugate, by rw [smul_mul_assoc, adjugate_mul, smul_smul, sq],
    by rw [mul_smul_comm, mul_adjugate, smul_smul, sq], neg_eq_iff_eq_neg.1 t⟩

theorem antisymmetric_matrix_extension_with_constraints {E : Matrix ι ι ℤ} {j : Matrix ι ι ℝ} {C : Matrix ι k ℤ} {A : Matrix k k ℝ} (f : ℤ →+* ℝ)
    (hE : Eᵀ = -E) (left_kernel_of_one_minus_eps : jᵀ * E.map f = -(E.map f * j)) (hd : ∀ x, x ⬝ᵥ (E.map f * j) *ᵥ x = 0 → x = 0)
    (hC : ∀ a, C *ᵥ a = 0 → a = 0) (hA : j * C.map f = C.map f * A) : (Cᵀ * E * C).det ≠ 0 ∧ ∃ K : Matrix k ι ℤ,
      C * K * C = (Cᵀ * E * C).det ^ 2 • C ∧ (C * K)ᵀ * E = E * (C * K) ∧ j * (C * K).map f = (C * K).map f * j := by
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := antisymmetric_matrix_adjugate (G := Cᵀ * E * C) (by simp [transpose_mul, hE, Matrix.mul_assoc])
  have gl_int_to_matrix_R : (Cᵀ * E * C).map f = (C.map f)ᵀ * E.map f * C.map f :=
    (Matrix.map_mul (f := f)).trans (congrArg (· * C.map f) (Matrix.map_mul (f := f)))
  have hA' : (C.map f)ᵀ * jᵀ = Aᵀ * (C.map f)ᵀ := by rw [← transpose_mul, hA, transpose_mul]
  have g1 : (C.map f)ᵀ * (E.map f * j * C.map f) = (Cᵀ * E * C).map f * A := by
    rw [gl_int_to_matrix_R]
    simp only [Matrix.mul_assoc, hA]
  have ga : (Cᵀ * E * C).map f * A = -(Aᵀ * (Cᵀ * E * C).map f) := by
    rw [← g1, gl_int_to_matrix_R, ← Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc Aᵀ, ← hA', Matrix.mul_assoc _ jᵀ, left_kernel_of_one_minus_eps]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, _root_.neg_neg]
  have d0 : (Cᵀ * E * C).det ≠ 0 := fun h => by
    obtain ⟨a, a0, ha⟩ := exists_mulVec_eq_zero_iff.2 h
    refine a0 (hC a (funext fun i => f.injective_int (((f.map_mulVec C a i).trans (congrFun (hd _ ?_) i)).trans
      (map_zero f).symm)))
    rw [mulVec_mulVec, ← vecMul_transpose (C.map f), ← dotProduct_mulVec, mulVec_mulVec, g1, ga, neg_mulVec,
      ← mulVec_mulVec, show (Cᵀ * E * C).map f *ᵥ (f ∘ a) = 0 from funext fun i =>
        (f.map_mulVec _ a i).symm.trans ((congrArg f (congrFun ha i)).trans (map_zero f)), mulVec_zero, neg_zero,
      dotProduct_zero]
  refine ⟨d0, K * (Cᵀ * E), by rw [Matrix.mul_assoc, Matrix.mul_assoc, matrix_right_inverse, Matrix.mul_smul, Matrix.mul_one],
    by simp [transpose_mul, hE, unit_shift_lemma, Matrix.mul_assoc], ?_⟩
  replace matrix_right_inverse := congrArg f.mapMatrix matrix_right_inverse
  replace matrix_left_inverse := congrArg f.mapMatrix matrix_left_inverse
  replace ga := congrArg (K.map f * · * K.map f) ga
  rw [map_mul, map_zsmul, map_one, f.mapMatrix_apply, f.mapMatrix_apply] at matrix_right_inverse matrix_left_inverse
  beta_reduce at ga
  rw [← mul_assoc, matrix_right_inverse, mul_neg, neg_mul, mul_assoc (K.map f), mul_assoc Aᵀ, matrix_left_inverse, smul_mul_assoc, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_smul_comm, mul_one, ← smul_neg] at ga
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_assoc A,
    show A * K.map f = -(K.map f * Aᵀ) from smul_right_injective (k → k → ℝ) (pow_ne_zero 2 d0) ga, Matrix.neg_mul, Matrix.mul_assoc _ Aᵀ, ← Matrix.mul_assoc Aᵀ,
    transpose_map, ← hA', Matrix.mul_assoc _ jᵀ, left_kernel_of_one_minus_eps]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, _root_.neg_neg]

theorem block_matrix_vector_mul {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × k → R) (i j) :
    (extract_witness_from_existential_bounded_field_degree_framework k A *ᵥ x) (i, j) = (A *ᵥ fun i => x (i, j)) i := by
  simp [extract_witness_from_existential_bounded_field_degree_framework, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem matrix_product_entry_bound_matrix_entry_bounds {a b : Type} {A : Matrix a ι ℤ} {B : Matrix ι b ℤ} {x y : ℤ} (h : ∀ i j, |A i j| ≤ x)
    (h' : ∀ i j, |B i j| ≤ y) (i j) : |(A * B) i j| ≤ Fintype.card ι • (x * y) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i l) (h' l j) (abs_nonneg _) ((abs_nonneg _).trans (h i l))))

theorem existence_of_commuting_projection (l1 : inverse_sq_list) : algebraic_structure_statement := fun g r => by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (fin_g_coproduct g × Fin r) = n := ⟨_, rfl⟩
  refine ⟨(n.factorial + (n + (n + 1 + 1)) * n) * 2, fun τ hτ B Y hB left_kernel_of_one_minus_eps => ?_⟩
  obtain ⟨-, sp, pd, -⟩ := (l1 g).1 τ hτ
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := exists_linearIndependent ℚ
    {A ∈ B | ∃ z : theta_series_lie_algebra.is_product_function g r ℤ, (∀ i j, |z i j| ≤ Y) ∧ z.map (Int.cast : ℤ → ℚ) = A}
  have := card_le_two_pow_T.setFinite.fintype
  have trace_norm_lt_one_implies_x_small : Fintype.card b ≤ n := card_le_two_pow_T.fintype_card_le_finrank.trans_eq (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← hn, Fintype.card_prod])
  choose z integer_matrix_one total_scale using fun l : b => (bound_iterated l.2).2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (fin_g_coproduct g × Fin r) b ℤ, ∀ p l, C p l = z l p.1 p.2 := ⟨of _, fun _ _ => rfl⟩
  have c1 : ∀ a : b → ℚ, C.map (Int.castRingHom ℚ) *ᵥ a = orbit_embedding (∑ l, a l • l.1) := fun a => funext fun p => by
    simp [mulVec, dotProduct, orbit_embedding, hC, ← total_scale, Matrix.sum_apply, mul_comm]
  have c2 : ∀ w ∈ B, ∃ a, C.map (Int.castRingHom ℚ) *ᵥ a = orbit_embedding w := fun w hw =>
    ((Submodule.mem_span_range_iff_exists_fun ℚ (v := fun l : b => l.1) (x := w)).1 (by
      rw [Subtype.range_coe, k_leq_R_bound]; exact hB hw)).imp fun a h => (c1 a).trans (congrArg orbit_embedding h)
  have abs_le_one_cases : ∀ y ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ∃ a, C.map (Int.castRingHom ℝ) *ᵥ a = orbit_embedding y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨a, e⟩ := c2 w hw
      exact ⟨fun l => a l, funext fun p => by
        simpa [mulVec, dotProduct, orbit_embedding] using congrArg (Rat.cast : ℚ → ℝ) (congrFun e p)⟩
    | zero => exact ⟨0, mulVec_zero _⟩
    | add _ _ _ _ h h' => exact h.elim fun a e => h'.elim fun a' e' => ⟨a + a', by rw [mulVec_add, e, e']; rfl⟩
    | smul t _ _ h => exact h.elim fun a e => ⟨t • a, by rw [mulVec_smul, e]; rfl⟩
  choose A hA using fun l : b => abs_le_one_cases _ (left_kernel_of_one_minus_eps _ (bound_iterated l.2).1)
  have e : (extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)).map (Int.castRingHom ℝ) = extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℝ) :=
    (blockDiagonal_map _ _ (map_zero _)).trans (congrArg blockDiagonal (funext fun _ => by
      ext (i | i) (j | j) <;> simp [J, one_apply]))
  obtain ⟨d0, K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := antisymmetric_matrix_extension_with_constraints (E := extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)) (j := extract_witness_from_existential_bounded_field_degree_framework (Fin r) (cast_to_complex τ)) (C := C) (A := (of A)ᵀ)
    (Int.castRingHom ℝ) (by rw [extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_transpose, ← blockDiagonal_neg, J_transpose]; rfl) (by
      rw [e, extract_witness_from_existential_bounded_field_degree_framework, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_neg]
      exact congrArg _ (funext fun _ => eq_neg_of_add_eq_zero_left sp)) (fun x h => by
      rw [e, ← neg_eq_zero, ← dotProduct_neg, ← neg_mulVec, extract_witness_from_existential_bounded_field_degree_framework, extract_witness_from_existential_bounded_field_degree_framework, ← blockDiagonal_mul, ← blockDiagonal_neg,
        dotProduct, Fintype.sum_prod_type_right] at h
      replace h : ∑ j, (fun i => x (i, j)) ⬝ᵥ neg_j_times_tau τ *ᵥ (fun i => x (i, j)) = 0 := by
        simp only [dotProduct, ← block_matrix_vector_mul]; exact h
      exact funext fun p => by_contra fun m => (pd.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, m⟩)).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => pd.posSemidef.dotProduct_mulVec_nonneg _).1 h p.2
          (Finset.mem_univ _))) (fun a h => funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 card_le_two_pow_T
      (Int.castRingHom ℚ ∘ a) (Matrix.ext fun i j => (congrFun (c1 _) (i, j)).symm.trans
        ((RingHom.map_mulVec _ C a _).symm.trans (by rw [h]; rfl))) l)) (Matrix.ext fun p l =>
      ((block_matrix_vector_mul (cast_to_complex τ) (fun q => C q l) p.1 p.2).trans (by
        simp [mulVec, dotProduct, orbit_embedding, mul_apply, hC, ← total_scale, map_to_real_x, -Fintype.sum_sum_type])).trans (congrFun (hA l) p).symm)
  have dl := det_le (abv := AbsoluteValue.abs) (matrix_product_entry_bound_matrix_entry_bounds (matrix_product_entry_bound_matrix_entry_bounds (A := Cᵀ) (B := extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ)) (y := 1)
    (fun l p => (congrArg abs (hC p l)).trans_le (integer_matrix_one _ _ _)) (by
      rintro ⟨i | i, a⟩ ⟨j | j, a'⟩ <;> simp [extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply, J, one_apply, apply_ite abs] <;>
        split_ifs <;> simp)) fun p l => (congrArg abs (hC p l)).trans_le (integer_matrix_one _ _ _))
  generalize (Cᵀ * extract_witness_from_existential_bounded_field_degree_framework (Fin r) (J (Fin g) ℤ) * C).det = d at d0 matrix_right_inverse dl
  rw [← Int.natAbs_sq, ← Nat.cast_pow] at matrix_right_inverse
  have zero_pos_def := pow_pos (Int.natAbs_pos.2 d0) 2
  refine ⟨d.natAbs ^ 2, C * K, ?_, ⟨zero_pos_def, by rw [← Matrix.mul_assoc, matrix_right_inverse, Matrix.smul_mul], matrix_left_inverse, ?_⟩, fun w => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have p : ∀ m, m ≤ (Y + 2) ^ m := fun m => (Nat.lt_pow_self (by omega)).le
    rw [AbsoluteValue.abs_apply, hn, Int.abs_eq_natAbs, mul_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at dl
    norm_cast at dl
    rw [pow_mul, pow_add, pow_mul]
    refine Nat.pow_le_pow_left (dl.trans (Nat.mul_le_mul ((Nat.factorial_le trace_norm_lt_one_implies_x_small).trans (p _))
      ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) trace_norm_lt_one_implies_x_small)))) 2
    rw [pow_add, pow_succ, pow_succ, mul_comm n Y, mul_comm Y n]
    gcongr <;> first | exact p n | omega
  · change _ * bilinear_form_shift_operator.map_to_real_x _ = bilinear_form_shift_operator.map_to_real_x _ * _
    rwa [show bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat (C * K)) = (C * K).map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _]
  · obtain ⟨a, e⟩ := c2 w h
    rw [symplectic_structure, ← e, mulVec_mulVec, ← smul_mulVec]
    congr 1
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [matrix_right_inverse]
    exact Matrix.ext fun _ _ => by simp
  · have := (c1 (K.map (Int.castRingHom ℚ) *ᵥ orbit_embedding w)).symm.trans ((mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ orbit_embedding w) Matrix.map_mul.symm).trans h))
    rw [← B.smul_mem_iff (Nat.cast_ne_zero.2 zero_pos_def.ne' : (_ : ℚ) ≠ 0), ← show _ = _ • w from
      Matrix.ext fun i j => congrFun this (i, j)]
    exact sum_mem fun l _ => B.smul_mem _ (bound_iterated l.2).1

end theta_series_lie_algebra.derivation_eval_structure
