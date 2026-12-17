module
public import Proofs.matrix_block_valuation_bounds
import Proofs.degree_weighted_log_bounds
import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.weak_weight_structure

variable {G G' : ℕ → ℕ}

private theorem det_bound_single (pivot : matrix_block_decomposition_bound G) (ι κ μ τ : Type) [Fintype ι] [Fintype κ]
    [Fintype μ] [Fintype τ] [DecidableEq κ] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (c : μ → τ → F) (l : τ → ι) (C : ℝ) (hA : 0 < height_correction_term_height_correction_bilinear_congruence w A) (hC : 0 ≤ C)
    (hc : ∀ b t, w (c b t) ≤ C) (h_forall_b_y : ∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) :
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ≤
      defect_quantity w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
        (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ * height_correction_term_height_correction_bilinear_congruence w A := by
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := pivot ι κ μ F w A hA
  set Θ : Matrix μ μ F := Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a) with hΘ
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  have orbit_separation : Matrix.of c * L = Matrix.fromCols 0 Θ := by
    ext b (a | a) <;> simp [hΘ, hL, Matrix.mul_apply, h_forall_b_y]
  have hLU : ∀ t x, (L * Matrix.fromBlocks P Q 0 R) t x =
      (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) x :=
    fun t x => by simp [hL, Matrix.mul_apply]
  have v_le_bound_expr : Matrix.of c * (L * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 (Θ * R) := by
    rw [← Matrix.mul_assoc, orbit_separation]
    ext b (a | a) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have theta_times_r_eq : ∀ b a, (Θ * R) b a =
      ∑ t, c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a) := by
    intro b a
    have e := congrFun (congrFun v_le_bound_expr b) (.inr a)
    rw [Matrix.mul_apply] at e
    simp only [hLU, Matrix.of_apply, Matrix.fromCols_apply_inr] at e
    exact e.symm
  have h_p_divides : ∀ b a, w ((Θ * R) b a) ≤ defect_quantity w (Fintype.card τ) * C := by
    intro b a
    rw [theta_times_r_eq]
    have := sum_bound_degree_weighted_bounds w Finset.univ
      (fun t => c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a)) hC fun t _ => by
        rw [map_mul]; simpa using mul_le_mul (hc b t) (hU (l t) (.inr a)) (w.nonneg _) hC
    rwa [Finset.card_univ] at this
  have h1 : w Θ.det * w R.det ≤
      defect_quantity w (Fintype.card μ).factorial * (defect_quantity w (Fintype.card τ) * C) ^ Fintype.card μ := by
    rw [← map_mul, ← Matrix.det_mul]
    exact determinant_bound_by_hadamard w _ (mul_nonneg (abs_val_nonneg w (Nat.cast_nonneg _)) hC) h_p_divides
  have h2 : height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det ≤ defect_quantity w (Fintype.card κ).factorial :=
    hadamard_determinant_bound_degree_weighted_bounds w _ P fun α a => by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV := nonneg_degree_weighted_bounds_3 w A
  have hV1 := nonneg_degree_weighted_bounds_3 w (fun α => A α ∘ .inl)
  have hS1 : 0 ≤ defect_quantity w (Fintype.card μ).factorial * (defect_quantity w (Fintype.card τ) * C) ^ Fintype.card μ :=
    mul_nonneg (abs_val_nonneg w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (abs_val_nonneg w (Nat.cast_nonneg _)) hC) _)
  have hconst : defect_quantity w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ =
      defect_quantity w (Fintype.card μ).factorial * (defect_quantity w (Fintype.card τ) * C) ^ Fintype.card μ *
        defect_quantity w (Fintype.card κ).factorial := by
    rw [← multiplicative_degree_weighted_bounds, ← multiplicative_degree_weighted_bounds, ← pow_degree_weighted_bounds, mul_pow]; ring
  rw [hconst]
  calc w Θ.det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl)
      ≤ w Θ.det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * (height_correction_term_height_correction_bilinear_congruence w A * (w P.det * w R.det)) :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) hV1) hPR
    _ = (w Θ.det * w R.det) * (height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det) * height_correction_term_height_correction_bilinear_congruence w A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (mul_nonneg hV1 (w.nonneg _)) hS1) hV

private theorem det_bound_symmetric (pivot : matrix_block_decomposition_bound G) (ι κ μ τ : Type) [Fintype ι]
    [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ] [DecidableEq μ] (F : Type) [Field F]
    (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F) (l r : τ → ι) (hA : 0 < height_correction_term_height_correction_bilinear_congruence w A)
    (hc : ∀ t, w (c t) ≤ 1)
    (delta_bound_hypothesis : ∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧
      ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) :
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ^ 2 ≤
      defect_quantity w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
        (Fintype.card τ : ℝ) ^ Fintype.card μ)) * height_correction_term_height_correction_bilinear_congruence w A ^ 2 := by
  classical
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := pivot ι κ μ F w A hA
  set B : Matrix μ μ F := Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b) with hB
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  set L' : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (r t) x with hL'
  set U : Matrix (κ ⊕ μ) (κ ⊕ μ) F := Matrix.fromBlocks P Q 0 R with submatrix_def
  have hentry : ∀ (X Y : Matrix τ (κ ⊕ μ) F) x y,
      (X.transpose * Matrix.diagonal c * Y) x y = ∑ t, c t * X t x * Y t y := by
    intro X Y x y
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hD : L.transpose * Matrix.diagonal c * L' = Matrix.fromBlocks 0 0 0 B := by
    ext (a | a) (b | b) <;> simp [hentry, delta_bound_hypothesis, hB, hL, hL']
  have hB' : (L * U).transpose * Matrix.diagonal c * (L' * U) =
      Matrix.fromBlocks 0 0 0 (R.transpose * B * R) := by
    have e : (L * U).transpose * Matrix.diagonal c * (L' * U) =
        U.transpose * (L.transpose * Matrix.diagonal c * L') * U := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hD, submatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hLU : ∀ (g : τ → ι) t x, ((Matrix.of fun t x => A (g t) x) * U) t x = (Matrix.of A * U) (g t) x :=
    fun g t x => by simp [Matrix.mul_apply]
  have transpose_mul_eq : ∀ a b, (R.transpose * B * R) a b =
      ∑ t, c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b) := by
    intro a b
    have e := congrFun (congrFun hB' (.inr a)) (.inr b)
    rw [hentry, hL, hL'] at e
    simp only [hLU] at e
    simpa using e.symm
  have h_p_divides : ∀ a b, w ((R.transpose * B * R) a b) ≤ defect_quantity w (Fintype.card τ) * 1 := by
    intro a b
    rw [transpose_mul_eq]
    have := sum_bound_degree_weighted_bounds w Finset.univ
      (fun t => c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b)) zero_le_one
      fun t _ => by
        rw [map_mul, map_mul]
        simpa using mul_le_mul (mul_le_mul (hc t) (hU (l t) (.inr a)) (w.nonneg _) zero_le_one)
          (hU (r t) (.inr b)) (w.nonneg _) (by norm_num)
    rwa [Finset.card_univ] at this
  have hS1 : 0 ≤ defect_quantity w (Fintype.card μ).factorial * (defect_quantity w (Fintype.card τ) * 1) ^ Fintype.card μ :=
    mul_nonneg (abs_val_nonneg w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (abs_val_nonneg w (Nat.cast_nonneg _)) zero_le_one) _)
  have h1 : w B.det * w R.det ^ 2 ≤
      defect_quantity w (Fintype.card μ).factorial * (defect_quantity w (Fintype.card τ) * 1) ^ Fintype.card μ := by
    have := determinant_bound_by_hadamard w _ (mul_nonneg (abs_val_nonneg w (Nat.cast_nonneg _)) zero_le_one) h_p_divides
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_mul, map_mul] at this
    calc w B.det * w R.det ^ 2 = w R.det * w B.det * w R.det := by ring
      _ ≤ _ := this
  have h2 : height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det ≤ defect_quantity w (Fintype.card κ).factorial :=
    hadamard_determinant_bound_degree_weighted_bounds w _ P fun α a => by
      simpa [submatrix_def, Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV1 := nonneg_degree_weighted_bounds_3 w (fun α => A α ∘ .inl)
  have hS2 : 0 ≤ height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det := mul_nonneg hV1 (w.nonneg _)
  have hconst : defect_quantity w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) =
      defect_quantity w (Fintype.card μ).factorial * (defect_quantity w (Fintype.card τ) * 1) ^ Fintype.card μ *
        defect_quantity w (Fintype.card κ).factorial ^ 2 := by
    rw [mul_one, ← multiplicative_degree_weighted_bounds, ← multiplicative_degree_weighted_bounds, ← pow_degree_weighted_bounds, ← pow_degree_weighted_bounds]; ring
  rw [hconst]
  calc w B.det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ^ 2
      ≤ w B.det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ^ 2 * (height_correction_term_height_correction_bilinear_congruence w A * (w P.det * w R.det)) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) (sq_nonneg _)) (one_le_pow₀ hPR)
    _ = (w B.det * w R.det ^ 2) * (height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det) ^ 2 * height_correction_term_height_correction_bilinear_congruence w A ^ 2 := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ hS2 h2 2) (sq_nonneg _) hS1)
        (sq_nonneg _)

private theorem det_bound_change_basis (pivot : matrix_block_decomposition_bound G) (ι ι' κ κ' μ : Type) [Fintype ι]
    [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ] [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ]
    (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F)
    (j : ι → ι') (m : κ → κ' → F) (hA : 0 < height_correction_term_height_correction_bilinear_congruence w A) (hA' : 0 < height_correction_term_height_correction_bilinear_congruence w A')
    (hl : ∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a')
    (hr : ∀ α b, A' (j α) (.inr b) = A α (.inr b)) :
    height_correction_term_height_correction_bilinear_congruence w A * height_correction_term_height_correction_bilinear_congruence w (fun α => A' α ∘ .inl) ≤
      defect_quantity w ((Fintype.card κ').factorial * ((Fintype.card μ).factorial *
        (Fintype.card ι : ℝ) ^ Fintype.card μ) *
        (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) ^ Fintype.card μ *
        (Fintype.card (κ ⊕ μ)).factorial) * (height_correction_term_height_correction_bilinear_congruence w A' * height_correction_term_height_correction_bilinear_congruence w fun α => A α ∘ .inl) := by
  obtain ⟨P, Q, R, c, hU, hc, hcU, hP, hPR⟩ := pivot ι κ μ F w A hA
  set mat_of_sum : Matrix μ κ F := Matrix.of fun b a => ∑ α, c b α * A α (.inl a) with alg_indep_t
  set set_matrix : Matrix μ μ F := Matrix.of fun b a => ∑ α, c b α * A α (.inr a) with hTμ
  have hT : c * Matrix.of A = Matrix.fromCols mat_of_sum set_matrix := by
    ext b (a | a) <;> simp [alg_indep_t, hTμ, Matrix.mul_apply]
  have hTU : Matrix.fromCols mat_of_sum set_matrix * Matrix.fromBlocks P Q 0 R = Matrix.fromCols 0 1 := by
    rw [← hT, Matrix.mul_assoc, hcU]
  have h_intro_var_11 : mat_of_sum * P = 0 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inl a)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have det_eq_one_x : P.det ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hP
    linarith
  have valuation_subring_integral_2 : mat_of_sum = 0 :=
    calc mat_of_sum = mat_of_sum * P * P⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr det_eq_one_x), Matrix.mul_one]
      _ = 0 := by rw [h_intro_var_11, Matrix.zero_mul]
  have hTR : set_matrix * R = 1 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inr a)
    rw [valuation_subring_integral_2] at e
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have det_bound_divisibility : w set_matrix.det * w R.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, hTR, Matrix.det_one, map_one]
  have h_forall_b_y : ∀ b a', ∑ α, c b α * A' (j α) (.inl a') = 0 := by
    intro b a'
    simp only [hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : ∑ α, c b α * A α (.inl a) = 0 := by
      have := congrFun (congrFun valuation_subring_integral_2 b) a
      simpa [alg_indep_t] using this
    calc ∑ α, c b α * (A α (.inl a) * m a a') = (∑ α, c b α * A α (.inl a)) * m a a' := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, zero_mul]
  have hC : 0 ≤ defect_quantity w (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) :=
    abs_val_nonneg w (Nat.cast_nonneg _)
  have hf := det_bound_single pivot ι' κ' μ ι F w A' c j _ hA' hC hc h_forall_b_y
  have hΘ : (Matrix.of fun b a => ∑ α, c b α * A' (j α) (.inr a)) = set_matrix := by
    ext b a; simp [hTμ, hr]
  rw [hΘ] at hf
  have hAU := hadamard_determinant_bound_degree_weighted_bounds w A _ hU
  rw [Matrix.det_fromBlocks_zero₂₁, map_mul] at hAU
  have hV := nonneg_degree_weighted_bounds_3 w A
  have hV1 := nonneg_degree_weighted_bounds_3 w (fun α => A α ∘ .inl)
  have hV1' := nonneg_degree_weighted_bounds_3 w (fun α => A' α ∘ .inl)
  have det_diophantine : 0 ≤ defect_quantity w (Fintype.card (κ ⊕ μ)).factorial := abs_val_nonneg w (Nat.cast_nonneg _)
  have is_valuation_ring : height_correction_term_height_correction_bilinear_congruence w A * w R.det ≤
      defect_quantity w (Fintype.card (κ ⊕ μ)).factorial * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) :=
    calc height_correction_term_height_correction_bilinear_congruence w A * w R.det ≤ height_correction_term_height_correction_bilinear_congruence w A * w R.det * (height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det) :=
          le_mul_of_one_le_right (mul_nonneg hV (w.nonneg _)) hP
      _ = height_correction_term_height_correction_bilinear_congruence w A * (w P.det * w R.det) * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAU hV1
  have hconst : ∀ a b d : ℝ, defect_quantity w (a * b ^ Fintype.card μ * d) =
      defect_quantity w a * defect_quantity w b ^ Fintype.card μ * defect_quantity w d := fun a b d => by
    rw [pow_degree_weighted_bounds, multiplicative_degree_weighted_bounds, multiplicative_degree_weighted_bounds]
  calc height_correction_term_height_correction_bilinear_congruence w A * height_correction_term_height_correction_bilinear_congruence w (fun α => A' α ∘ .inl)
      = height_correction_term_height_correction_bilinear_congruence w A * height_correction_term_height_correction_bilinear_congruence w (fun α => A' α ∘ .inl) * (w set_matrix.det * w R.det) := by rw [det_bound_divisibility, mul_one]
    _ = (height_correction_term_height_correction_bilinear_congruence w A * w R.det) * (w set_matrix.det * height_correction_term_height_correction_bilinear_congruence w (fun α => A' α ∘ .inl)) := by ring
    _ ≤ (defect_quantity w (Fintype.card (κ ⊕ μ)).factorial * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl)) *
          (defect_quantity w ((Fintype.card κ').factorial * ((Fintype.card μ).factorial *
            (Fintype.card ι : ℝ) ^ Fintype.card μ)) *
            defect_quantity w (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) ^ Fintype.card μ *
            height_correction_term_height_correction_bilinear_congruence w A') :=
        mul_le_mul is_valuation_ring hf (mul_nonneg (w.nonneg _) hV1') (mul_nonneg det_diophantine hV1)
    _ = _ := by rw [hconst]; ring

private theorem lift_bound_linear (hG : Lift G G') (i k m t : ℕ) :
    k.factorial * (m.factorial * t ^ m) ≤ G' (i + k + m + t) := by
  have h := hG.1
  have hk : k ≤ G^[0] (i + k + m + t) := by show k ≤ i + k + m + t; omega
  have hm : m ≤ G^[0] (i + k + m + t) := by show m ≤ i + k + m + t; omega
  have ht : t ≤ G^[0] (i + k + m + t) := by show t ≤ i + k + m + t; omega
  have h1 : m.factorial * t ^ m ≤ G^[2] (i + k + m + t) :=
    h.entropy_subadditive (h.factorial_leq_growth hm) (h.two_pow_q_le_C ht hm)
  have h2 : k.factorial ≤ G^[2] (i + k + m + t) := h.up (h.factorial_leq_growth hk) (by norm_num)
  exact hG.le (h.entropy_subadditive h2 h1) (by norm_num)

private theorem lift_bound_quadratic (hG : Lift G G') (i k m t : ℕ) :
    k.factorial ^ 2 * (m.factorial * t ^ m) ≤ G' (i + k + m + t) := by
  have h := hG.1
  have hk : k ≤ G^[0] (i + k + m + t) := by show k ≤ i + k + m + t; omega
  have hm : m ≤ G^[0] (i + k + m + t) := by show m ≤ i + k + m + t; omega
  have ht : t ≤ G^[0] (i + k + m + t) := by show t ≤ i + k + m + t; omega
  have h1 : m.factorial * t ^ m ≤ G^[2] (i + k + m + t) :=
    h.entropy_subadditive (h.factorial_leq_growth hm) (h.two_pow_q_le_C ht hm)
  have h2 : k.factorial * k.factorial ≤ G^[2] (i + k + m + t) :=
    h.entropy_subadditive (h.factorial_leq_growth hk) (h.factorial_leq_growth hk)
  rw [sq]
  exact hG.le (h.entropy_subadditive h2 h1) (by norm_num)

private theorem lift_bound_mixed (hG : Lift G G') (i i' k k' m : ℕ) :
    k'.factorial * (m.factorial * i ^ m) * G (i + k + m) ^ m * (k + m).factorial ≤
      G' (i + i' + k + k' + m) := by
  have h := hG.1
  have hk' : k' ≤ G^[0] (i + i' + k + k' + m) := by show k' ≤ i + i' + k + k' + m; omega
  have hm : m ≤ G^[0] (i + i' + k + k' + m) := by show m ≤ i + i' + k + k' + m; omega
  have hi : i ≤ G^[0] (i + i' + k + k' + m) := by show i ≤ i + i' + k + k' + m; omega
  have final_assembly_result : k + m ≤ G^[0] (i + i' + k + k' + m) := by show k + m ≤ i + i' + k + k' + m; omega
  have h_sum_le_iterate : i + k + m ≤ G^[0] (i + i' + k + k' + m) := by
    show i + k + m ≤ i + i' + k + k' + m; omega
  have a1 : m.factorial * i ^ m ≤ G^[2] (i + i' + k + k' + m) :=
    h.entropy_subadditive (h.factorial_leq_growth hm) (h.two_pow_q_le_C hi hm)
  have a2 : k'.factorial * (m.factorial * i ^ m) ≤ G^[3] (i + i' + k + k' + m) :=
    h.entropy_subadditive (h.up (h.factorial_leq_growth hk') (by norm_num)) a1
  have a3 : G (i + k + m) ^ m ≤ G^[2] (i + i' + k + k' + m) :=
    h.two_pow_q_le_C (h.iterate_bound_apply_g h_sum_le_iterate) (h.up hm (by norm_num))
  have a_le_t_minus_invR_times_J_with_Q : k'.factorial * (m.factorial * i ^ m) * G (i + k + m) ^ m ≤ G^[4] (i + i' + k + k' + m) :=
    h.entropy_subadditive a2 (h.up a3 (by norm_num))
  exact hG.le (h.entropy_subadditive a_le_t_minus_invR_times_J_with_Q (h.up (h.factorial_leq_growth final_assembly_result) (by norm_num))) (by norm_num)

theorem nullstellensatz_main : lift_implies_determinant_bounds := by
  intro G G' hG pivot
  refine ⟨?_, ?_, ?_⟩
  · intro ι κ μ τ _ _ _ _ _ _ F _ w A c l hA hc h_forall_b_y
    have hb := det_bound_single pivot ι κ μ τ F w A c l 1 hA zero_le_one hc h_forall_b_y
    rw [one_pow, mul_one] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (auxiliary_seq_monotone w ?_) (nonneg_degree_weighted_bounds_3 w A))
    exact_mod_cast lift_bound_linear hG _ _ _ _
  · intro ι κ μ τ _ _ _ _ _ _ F _ w A c l r hA hc delta_bound_hypothesis
    refine (det_bound_symmetric pivot ι κ μ τ F w A c l r hA hc delta_bound_hypothesis).trans
      (mul_le_mul_of_nonneg_right (auxiliary_seq_monotone w ?_) (sq_nonneg _))
    exact_mod_cast lift_bound_quadratic hG _ _ _ _
  · intro ι ι' κ κ' μ _ _ _ _ _ _ _ _ F _ w A A' j m hA hA' hl hr
    refine (det_bound_change_basis pivot ι ι' κ κ' μ F w A A' j m hA hA' hl hr).trans
      (mul_le_mul_of_nonneg_right (auxiliary_seq_monotone w ?_)
        (mul_nonneg (nonneg_degree_weighted_bounds_3 w _) (nonneg_degree_weighted_bounds_3 w _)))
    rw [Fintype.card_sum]
    exact_mod_cast lift_bound_mixed hG _ _ _ _ _

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
