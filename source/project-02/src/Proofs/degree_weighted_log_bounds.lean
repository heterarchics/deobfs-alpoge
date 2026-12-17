module
public import Proofs.determinant_inequality_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.weak_weight_structure

section h_section_name
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem abs_val_nonneg {N : ℝ} (hN : 0 ≤ N) : 0 ≤ defect_quantity w N := by
  unfold defect_quantity; split_ifs <;> linarith

theorem auxiliary_seq_monotone {N N' : ℝ} (h : N ≤ N') : defect_quantity w N ≤ defect_quantity w N' := by
  unfold defect_quantity; split_ifs <;> linarith

theorem multiplicative_degree_weighted_bounds (N N' : ℝ) : defect_quantity w N * defect_quantity w N' = defect_quantity w (N * N') := by
  unfold defect_quantity; split_ifs <;> simp

theorem pow_degree_weighted_bounds (N : ℝ) (n : ℕ) : defect_quantity w N ^ n = defect_quantity w (N ^ n) := by
  unfold defect_quantity; split_ifs <;> simp

theorem sum_bound_degree_weighted_bounds {α : Type} (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ s, w (f x) ≤ M) : w (∑ x ∈ s, f x) ≤ defect_quantity w s.card * M := by
  unfold defect_quantity
  split_ifs with h
  · rw [one_mul]
    exact Finset.sum_induction f (fun y => w y ≤ M) (fun a b ha hb => (h a b).trans (max_le ha hb))
      (by simpa using hM) hf
  · calc w (∑ x ∈ s, f x) ≤ ∑ x ∈ s, w (f x) := AbsoluteValue.sum_le w s f
      _ ≤ ∑ _x ∈ s, M := Finset.sum_le_sum hf
      _ = s.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

theorem determinant_bound_by_hadamard {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n F) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ a b, w (B a b) ≤ M) : w B.det ≤ defect_quantity w (Fintype.card n).factorial * M ^ Fintype.card n := by
  rw [Matrix.det_apply]
  have := sum_bound_degree_weighted_bounds w Finset.univ (fun σ : Equiv.Perm n => Equiv.Perm.sign σ • ∏ i, B (σ i) i)
    (pow_nonneg hM (Fintype.card n)) fun σ _ => by
      have hs : w (Equiv.Perm.sign σ • ∏ i, B (σ i) i) = ∏ i, w (B (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_prod]
      rw [hs, ← Finset.card_univ (α := n), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
  rwa [Finset.card_univ, Fintype.card_perm] at this

theorem nonneg_degree_weighted_bounds_3 {ι κ : Type} [Fintype κ] [DecidableEq κ] (A : ι → κ → F) : 0 ≤ height_correction_term_height_correction_bilinear_congruence w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem hadamard_determinant_bound_degree_weighted_bounds {ι n : Type} [Fintype n] [DecidableEq n] (A : ι → n → F) (U : Matrix n n F)
    (h : ∀ α a, w ((Matrix.of A * U) α a) ≤ 1) : height_correction_term_height_correction_bilinear_congruence w A * w U.det ≤ defect_quantity w (Fintype.card n).factorial := by
  unfold height_correction_term_height_correction_bilinear_congruence
  rw [Real.iSup_mul_of_nonneg (w.nonneg _)]
  refine Real.iSup_le (fun f => ?_) (abs_val_nonneg w (Nat.cast_nonneg _))
  rw [← map_mul, ← Matrix.det_mul]
  have := determinant_bound_by_hadamard w ((Matrix.of fun b a => A (f b) a) * U) zero_le_one fun b a => by
    simpa [Matrix.mul_apply] using h (f b) a
  simpa using this

end h_section_name

theorem pivot_minor_bound (pivot : block_decomposition_property) (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ]
    [Fintype τ] [DecidableEq κ] [DecidableEq μ] : ∃ N : ℝ, 0 ≤ N ∧ ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ)
      (A : ι → κ ⊕ μ → F) (c : μ → τ → F) (l : τ → ι) (C : ℝ), 0 < height_correction_term_height_correction_bilinear_congruence w A → 0 ≤ C → (∀ b t, w (c b t) ≤ C) →
      (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ≤
        defect_quantity w N * C ^ Fintype.card μ * height_correction_term_height_correction_bilinear_congruence w A := by
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  refine ⟨(Fintype.card κ).factorial * ((Fintype.card μ).factorial * (Fintype.card τ : ℝ) ^ Fintype.card μ),
    by positivity, fun F _ w A c l C hA hC hc h_forall_b_y => ?_⟩
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := hN₀ F w A hA
  set Θ : Matrix μ μ F := Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a) with hΘ
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  have orbit_separation : Matrix.of c * L = Matrix.fromCols 0 Θ := by
    ext b (a | a) <;> simp [hΘ, hL, Matrix.mul_apply, h_forall_b_y]
  have hLU : ∀ t x, (L * Matrix.fromBlocks P Q 0 R) t x = (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) x :=
    fun t x => by simp [hL, Matrix.mul_apply]
  have v_le_bound_expr : Matrix.of c * (L * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 (Θ * R) := by
    rw [← Matrix.mul_assoc, orbit_separation]
    ext b (a | a) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have theta_times_r_eq : ∀ b a, (Θ * R) b a = ∑ t, c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a) := by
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

theorem determinant_inequality_from_pivot (pivot : block_decomposition_property) : determinant_inequality_property := by
  intro ι κ μ τ _ _ _ _ _ _
  obtain ⟨N, -, hN⟩ := pivot_minor_bound pivot ι κ μ τ
  refine ⟨N, fun F _ w A c l hA hc h_forall_b_y => ?_⟩
  simpa using hN F w A c l 1 hA zero_le_one hc h_forall_b_y

theorem bilinear_determinant_inequality_from_pivot (pivot : block_decomposition_property) : bilinear_determinant_inequality_property := by
  intro ι κ μ τ _ _ _ _ _ _
  classical
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  refine ⟨(Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial * (Fintype.card τ : ℝ) ^ Fintype.card μ),
    fun F _ w A c l r hA hc delta_bound_hypothesis => ?_⟩
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := hN₀ F w A hA
  set G : Matrix μ μ F := Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b) with hG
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
  have hD : L.transpose * Matrix.diagonal c * L' = Matrix.fromBlocks 0 0 0 G := by
    ext (a | a) (b | b) <;> simp [hentry, delta_bound_hypothesis, hG, hL, hL']
  have hG' : (L * U).transpose * Matrix.diagonal c * (L' * U) = Matrix.fromBlocks 0 0 0 (R.transpose * G * R) := by
    have e : (L * U).transpose * Matrix.diagonal c * (L' * U) =
        U.transpose * (L.transpose * Matrix.diagonal c * L') * U := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hD, submatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hLU : ∀ (g : τ → ι) t x, ((Matrix.of fun t x => A (g t) x) * U) t x = (Matrix.of A * U) (g t) x :=
    fun g t x => by simp [Matrix.mul_apply]
  have h_transpose_eq_2 : ∀ a b, (R.transpose * G * R) a b =
      ∑ t, c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b) := by
    intro a b
    have e := congrFun (congrFun hG' (.inr a)) (.inr b)
    rw [hentry, hL, hL'] at e
    simp only [hLU] at e
    simpa using e.symm
  have h_p_divides : ∀ a b, w ((R.transpose * G * R) a b) ≤ defect_quantity w (Fintype.card τ) * 1 := by
    intro a b
    rw [h_transpose_eq_2]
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
  have h1 : w G.det * w R.det ^ 2 ≤
      defect_quantity w (Fintype.card μ).factorial * (defect_quantity w (Fintype.card τ) * 1) ^ Fintype.card μ := by
    have := determinant_bound_by_hadamard w _ (mul_nonneg (abs_val_nonneg w (Nat.cast_nonneg _)) zero_le_one) h_p_divides
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_mul, map_mul] at this
    calc w G.det * w R.det ^ 2 = w R.det * w G.det * w R.det := by ring
      _ ≤ _ := this
  have h2 : height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det ≤ defect_quantity w (Fintype.card κ).factorial :=
    hadamard_determinant_bound_degree_weighted_bounds w _ P fun α a => by
      simpa [submatrix_def, Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV := nonneg_degree_weighted_bounds_3 w A
  have hV1 := nonneg_degree_weighted_bounds_3 w (fun α => A α ∘ .inl)
  have hS2 : 0 ≤ height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det := mul_nonneg hV1 (w.nonneg _)
  have hconst : defect_quantity w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) =
      defect_quantity w (Fintype.card μ).factorial * (defect_quantity w (Fintype.card τ) * 1) ^ Fintype.card μ *
        defect_quantity w (Fintype.card κ).factorial ^ 2 := by
    rw [mul_one, ← multiplicative_degree_weighted_bounds, ← multiplicative_degree_weighted_bounds, ← pow_degree_weighted_bounds, ← pow_degree_weighted_bounds]; ring
  rw [hconst]
  calc w G.det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ^ 2
      ≤ w G.det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ^ 2 * (height_correction_term_height_correction_bilinear_congruence w A * (w P.det * w R.det)) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) (sq_nonneg _)) (one_le_pow₀ hPR)
    _ = (w G.det * w R.det ^ 2) * (height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det) ^ 2 * height_correction_term_height_correction_bilinear_congruence w A ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ hS2 h2 2) (sq_nonneg _) hS1)
        (sq_nonneg _)

theorem submatrix_comparison_from_pivot (pivot : block_decomposition_property) : submatrix_comparison_property := by
  intro ι ι' κ κ' μ _ _ _ _ _ _ _ _
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  obtain ⟨N₁, -, h_bound_97⟩ := pivot_minor_bound pivot ι' κ' μ ι
  refine ⟨N₁ * max N₀ 0 ^ Fintype.card μ * (Fintype.card (κ ⊕ μ)).factorial,
    fun F _ w A A' j m hA hA' hl hr => ?_⟩
  obtain ⟨P, Q, R, c, hU, hc, hcU, hP, hPR⟩ := hN₀ F w A hA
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
  have hC : 0 ≤ defect_quantity w (max N₀ 0) := abs_val_nonneg w (le_max_right _ _)
  have hc' : ∀ b α, w (c b α) ≤ defect_quantity w (max N₀ 0) := fun b α => (hc b α).trans (auxiliary_seq_monotone w (le_max_left _ _))
  have hf := h_bound_97 F w A' c j (defect_quantity w (max N₀ 0)) hA' hC hc' h_forall_b_y
  have hΘ : (Matrix.of fun b a => ∑ α, c b α * A' (j α) (.inr a)) = set_matrix := by
    ext b a; simp [hTμ, hr]
  rw [hΘ] at hf
  have hAU := hadamard_determinant_bound_degree_weighted_bounds w A _ hU
  rw [Matrix.det_fromBlocks_zero₂₁, map_mul] at hAU
  have hV := nonneg_degree_weighted_bounds_3 w A
  have hV1 := nonneg_degree_weighted_bounds_3 w (fun α => A α ∘ .inl)
  have hV1' := nonneg_degree_weighted_bounds_3 w (fun α => A' α ∘ .inl)
  have det_diophantine : 0 ≤ defect_quantity w (Fintype.card (κ ⊕ μ)).factorial := abs_val_nonneg w (Nat.cast_nonneg _)
  have is_valuation_ring : height_correction_term_height_correction_bilinear_congruence w A * w R.det ≤ defect_quantity w (Fintype.card (κ ⊕ μ)).factorial * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) :=
    calc height_correction_term_height_correction_bilinear_congruence w A * w R.det ≤ height_correction_term_height_correction_bilinear_congruence w A * w R.det * (height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det) :=
          le_mul_of_one_le_right (mul_nonneg hV (w.nonneg _)) hP
      _ = height_correction_term_height_correction_bilinear_congruence w A * (w P.det * w R.det) * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAU hV1
  calc height_correction_term_height_correction_bilinear_congruence w A * height_correction_term_height_correction_bilinear_congruence w (fun α => A' α ∘ .inl)
      = height_correction_term_height_correction_bilinear_congruence w A * height_correction_term_height_correction_bilinear_congruence w (fun α => A' α ∘ .inl) * (w set_matrix.det * w R.det) := by rw [det_bound_divisibility, mul_one]
    _ = (height_correction_term_height_correction_bilinear_congruence w A * w R.det) * (w set_matrix.det * height_correction_term_height_correction_bilinear_congruence w (fun α => A' α ∘ .inl)) := by ring
    _ ≤ (defect_quantity w (Fintype.card (κ ⊕ μ)).factorial * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl)) *
          (defect_quantity w N₁ * defect_quantity w (max N₀ 0) ^ Fintype.card μ * height_correction_term_height_correction_bilinear_congruence w A') :=
        mul_le_mul is_valuation_ring hf (mul_nonneg (w.nonneg _) hV1') (mul_nonneg det_diophantine hV1)
    _ = _ := by rw [← multiplicative_degree_weighted_bounds, ← multiplicative_degree_weighted_bounds, ← pow_degree_weighted_bounds]; ring

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.weak_weight_structure

namespace bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois

theorem block_decomposition_implies_determinant_inequalities : matrix_side_implication := fun pivot =>
  ⟨weak_weight_structure.determinant_inequality_from_pivot pivot, weak_weight_structure.bilinear_determinant_inequality_from_pivot pivot, weak_weight_structure.submatrix_comparison_from_pivot pivot⟩

end bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois
