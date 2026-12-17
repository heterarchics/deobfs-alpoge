import Proofs.minkowski_reduced_basis

namespace bounded_height_framework.algebraic_number_theory_minkowski
open Matrix

private lemma matrix_product_entry_bound_matrix_quadratic_form_bounds_3 {m n o : Type} [Fintype n] {P : Matrix m n ℝ} {Q : Matrix n o ℝ} {c₁ c₂ : ℝ}
    (hP : ∀ i l, |P i l| ≤ c₁) (hQ : ∀ l j, |Q l j| ≤ c₂) (i : m) (j : o) :
    |(P * Q) i j| ≤ Fintype.card n * (c₁ * c₂) := by
  rw [Matrix.mul_apply]
  calc |∑ l, P i l * Q l j| ≤ ∑ l, |P i l * Q l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : n, c₁ * c₂ := by
        gcongr with l
        rw [abs_mul]
        exact mul_le_mul (hP i l) (hQ l j) (abs_nonneg _) ((abs_nonneg _).trans (hP i l))
    _ = Fintype.card n * (c₁ * c₂) := by simp

private lemma unimodular_det_eq_one {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ} (h : upper_triangular_ones N) :
    N.det = 1 := by
  rw [det_of_isLowerTriangular N (fun i j hij => h.2 i j (by simpa using hij))]
  simp [h.1]

private lemma integral_matrix_property_preserved_under_cast {d : ℕ} {U : Matrix (Fin d) (Fin d) ℤ} (h : upper_triangular_ones U) :
    upper_triangular_ones (U.map (Int.cast : ℤ → ℝ)) :=
  ⟨fun i => by simp [h.1 i], fun i j hij => by simp [h.2 i j hij]⟩

private lemma identity_matrix_has_property_algebraic_number_theory_minkowski {d : ℕ} : upper_triangular_ones (1 : Matrix (Fin d) (Fin d) ℤ) :=
  ⟨fun i => one_apply_eq i, fun _ _ hij => one_apply_ne hij.ne⟩

private lemma bounded_integer_matrix_approximation (k : ℕ) : ∀ d : ℕ, d ≤ 2 ^ k →
    ∀ N : Matrix (Fin d) (Fin d) ℝ, upper_triangular_ones N → ∃ U : Matrix (Fin d) (Fin d) ℤ, upper_triangular_ones U ∧
      ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ k ∧
        |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ k := by
  induction k with
  | zero =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | moller_character_formula
    · exact ⟨1, identity_matrix_has_property_algebraic_number_theory_minkowski, fun i => i.elim0⟩
    obtain rfl : d = 1 := by simp at hd; omega
    have hN1 : N = 1 := by
      ext i j
      rw [Subsingleton.elim i j, hN.1 j, one_apply_eq]
    subst hN1
    refine ⟨1, identity_matrix_has_property_algebraic_number_theory_minkowski, fun i j => ?_⟩
    rw [Subsingleton.elim i j]
    simp
  | succ k ih =>
    intro d hd N hN
    rcases Nat.eq_zero_or_pos d with rfl | moller_character_formula
    · exact ⟨1, identity_matrix_has_property_algebraic_number_theory_minkowski, fun i => i.elim0⟩
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, d = a + b ∧ a ≤ 2 ^ k ∧ b ≤ 2 ^ k := by
      rw [pow_succ] at hd
      exact ⟨(d + 1) / 2, d / 2, by omega, by omega, by omega⟩
    obtain ⟨A, ha_def_2⟩ : ∃ A : Matrix (Fin a) (Fin a) ℝ, A = N.submatrix (Fin.castAdd b) (Fin.castAdd b) := ⟨_, rfl⟩
    obtain ⟨B, b_def⟩ : ∃ B : Matrix (Fin b) (Fin b) ℝ, B = N.submatrix (Fin.natAdd a) (Fin.natAdd a) := ⟨_, rfl⟩
    obtain ⟨C, h_c_def_3⟩ : ∃ C : Matrix (Fin b) (Fin a) ℝ, C = N.submatrix (Fin.natAdd a) (Fin.castAdd b) := ⟨_, rfl⟩
    have hA : upper_triangular_ones A := by
      subst ha_def_2
      exact ⟨fun i => hN.1 _, fun i j hij => hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have hB : upper_triangular_ones B := by
      subst b_def
      exact ⟨fun i => hN.1 _, fun i j hij => hN.2 _ _ (by rw [Fin.lt_def] at hij ⊢; simpa using hij)⟩
    have h_submatrix_eq : N = (fromBlocks A 0 C B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      have h : fromBlocks A 0 C B = N.submatrix finSumFinEquiv finSumFinEquiv := by
        ext (p | p) (q | q)
        · simp [ha_def_2]
        · have := p.isLt
          simp only [fromBlocks_apply₁₂, Matrix.zero_apply, submatrix_apply, finSumFinEquiv_apply_left,
            finSumFinEquiv_apply_right]
          exact (hN.2 _ _ (by rw [Fin.lt_def]; simp; omega)).symm
        · simp [h_c_def_3]
        · simp [b_def]
      rw [h, submatrix_submatrix]
      simp
    obtain ⟨U₁, hU₁, hT₁⟩ := ih a ha A hA
    obtain ⟨U₂, hU₂, hT₂⟩ := ih b hb B hB
    obtain ⟨T₁, h_t_def⟩ : ∃ T, T = U₁.map (Int.cast : ℤ → ℝ) * A := ⟨_, rfl⟩
    obtain ⟨T₂, t2_eq_mapped⟩ : ∃ T, T = U₂.map (Int.cast : ℤ → ℝ) * B := ⟨_, rfl⟩
    rw [← h_t_def] at hT₁
    rw [← t2_eq_mapped] at hT₂
    have h_det_eq_10 : IsUnit T₁.det := by
      rw [h_t_def, det_mul, unimodular_det_eq_one (integral_matrix_property_preserved_under_cast hU₁),
        unimodular_det_eq_one hA]
      simp
    have term_huvawh : IsUnit T₂.det := by
      rw [t2_eq_mapped, det_mul, unimodular_det_eq_one (integral_matrix_property_preserved_under_cast hU₂),
        unimodular_det_eq_one hB]
      simp
    obtain ⟨Y, h_y_def_4⟩ : ∃ Y, Y = U₂.map (Int.cast : ℤ → ℝ) * C * T₁⁻¹ := ⟨_, rfl⟩
    obtain ⟨W, h_span⟩ : ∃ W : Matrix (Fin b) (Fin a) ℤ, W = Matrix.of fun i j => round (-Y i j) := ⟨_, rfl⟩
    obtain ⟨Z, z_def_3⟩ : ∃ Z, Z = W.map (Int.cast : ℤ → ℝ) + Y := ⟨_, rfl⟩
    have one_point_weighted_sum_probabilistic_independence_bounds : ∀ i j, |Z i j| ≤ 1 := by
      intro i j
      have h := abs_sub_round (-Y i j)
      rw [abs_sub_comm] at h
      have h' : Z i j = (round (-Y i j) : ℝ) - -Y i j := by
        simp [z_def_3, h_span]
      rw [h']
      linarith
    obtain ⟨V, h_eval_3⟩ : ∃ V : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℤ, V = fromBlocks U₁ 0 (W * U₁) U₂ :=
      ⟨_, rfl⟩
    have hWU : (W * U₁).map (Int.cast : ℤ → ℝ) = W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp [Matrix.mul_apply]
    have h_eq_identity : W.map (Int.cast : ℤ → ℝ) * U₁.map (Int.cast : ℤ → ℝ) * A + U₂.map (Int.cast : ℤ → ℝ) * C = Z * T₁ := by
      rw [z_def_3, Matrix.add_mul, h_y_def_4, Matrix.mul_assoc (U₂.map Int.cast * C), nonsing_inv_mul _ h_det_eq_10,
        Matrix.mul_one, h_t_def, Matrix.mul_assoc]
    have hT : V.map (Int.cast : ℤ → ℝ) * fromBlocks A 0 C B = fromBlocks T₁ 0 (Z * T₁) T₂ := by
      rw [h_eval_3, fromBlocks_map, hWU, fromBlocks_multiply, h_eq_identity, h_t_def, t2_eq_mapped]
      simp
    obtain ⟨X, h_ratio_quantity_eq⟩ : ∃ X, X = fromBlocks T₁⁻¹ 0 (-(T₂⁻¹ * Z)) T₂⁻¹ := ⟨_, rfl⟩
    have hX : X * fromBlocks T₁ 0 (Z * T₁) T₂ = 1 := by
      rw [h_ratio_quantity_eq, fromBlocks_multiply, nonsing_inv_mul _ h_det_eq_10, nonsing_inv_mul _ term_huvawh, Matrix.neg_mul,
        Matrix.mul_assoc]
      simp
    have moller_column_decomposition : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast moller_character_formula
    have hle : ∀ c : ℕ, c ≤ a + b → ((c : ℝ) ^ k ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * ((c : ℝ) ^ k * 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        (Fintype.card (Fin c) : ℝ) * (1 * (c : ℝ) ^ k) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1)) := by
      intro c hc
      have hc' : (c : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hc
      have house_pow_le_pow_house : (c : ℝ) ^ (k + 1) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := pow_le_pow_left₀ (by positivity) hc' _
      refine ⟨(pow_le_pow_left₀ (by positivity) hc' k).trans (pow_le_pow_right₀ moller_column_decomposition (Nat.le_succ k)), ?_, ?_⟩
      · rw [Fintype.card_fin, mul_one, ← pow_succ']
        exact house_pow_le_pow_house
      · rw [Fintype.card_fin, one_mul, ← pow_succ']
        exact house_pow_le_pow_house
    obtain ⟨hla, h_le_result, h_le_add_right⟩ := hle a (Nat.le_add_right a b)
    obtain ⟨hlb, hle_bound, h_le_add_2⟩ := hle b (Nat.le_add_left b a)
    have hbound : ∀ x y, |fromBlocks T₁ 0 (Z * T₁) T₂ x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) ∧
        |X x y| ≤ ((a + b : ℕ) : ℝ) ^ (k + 1) := by
      rintro (p | p) (q | q)
      · exact ⟨(hT₁ p q).1.trans hla, by simpa [h_ratio_quantity_eq] using (hT₁ p q).2.trans hla⟩
      · simpa [h_ratio_quantity_eq] using (by positivity : (0 : ℝ) ≤ ((a + b : ℕ) : ℝ) ^ (k + 1))
      · refine ⟨(matrix_product_entry_bound_matrix_quadratic_form_bounds_3 one_point_weighted_sum_probabilistic_independence_bounds (fun l j => (hT₁ l j).1) p q).trans h_le_add_right, ?_⟩
        simp only [h_ratio_quantity_eq, fromBlocks_apply₂₁, Matrix.neg_apply, abs_neg]
        exact (matrix_product_entry_bound_matrix_quadratic_form_bounds_3 (fun i l => (hT₂ i l).2) one_point_weighted_sum_probabilistic_independence_bounds p q).trans hle_bound
      · exact ⟨(hT₂ p q).1.trans hlb, by simpa [h_ratio_quantity_eq] using (hT₂ p q).2.trans hlb⟩
    refine ⟨V.submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, fun i j => ?_⟩
    · have hdiag : ∀ x, V x x = 1 := by
        rintro (p | p)
        · simp [h_eval_3, hU₁.1 p]
        · simp [h_eval_3, hU₂.1 p]
      have h_vanishes_2 : ∀ x y, finSumFinEquiv x < finSumFinEquiv y → V x y = 0 := by
        rintro (p | p) (q | q) h <;> simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h
        · simp [h_eval_3, hU₁.2 p q (Fin.lt_def.mpr h)]
        · simp [h_eval_3]
        · have := q.isLt
          omega
        · simp [h_eval_3, hU₂.2 p q (Fin.lt_def.mpr (by omega))]
      refine ⟨fun i => hdiag _, fun i j hij => h_vanishes_2 _ _ (by simpa using hij)⟩
    · rw [← submatrix_map, h_submatrix_eq, submatrix_mul_equiv, hT, inv_submatrix_equiv, inv_eq_left_inv hX]
      exact hbound _ _

theorem unitriangular_integer_factorization_algebraic_number_theory_minkowski_2 : unitriangular_integer_factorization_algebraic_number_theory_minkowski_3 := fun d N hN =>
  bounded_integer_matrix_approximation (Nat.clog 2 d) d (Nat.le_pow_clog (by norm_num) d) N hN

end bounded_height_framework.algebraic_number_theory_minkowski
