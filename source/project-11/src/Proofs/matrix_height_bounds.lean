import Proofs.number_field_height_norm
import Proofs.house_measure_properties

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial bounded_height_framework.D

def degree_bound_formula_root_height_bound_homogenization_3 (a N _d : ℕ) : ℕ :=
  2 * (N + 1) ^ 2 * (a * N + N + 1)

section section_block_2

variable {F : Type} [Field F] [NumberField F]

private theorem matrix_power_height_bound_root_height_bound_homogenization {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i j, house_sum_multivariate_polynomial_homogeneous_2 (M i j) ≤ B) (k : ℕ) (i j : n) :
    house_sum_multivariate_polynomial_homogeneous_2 ((M ^ k) i j) ≤ (Fintype.card n * B) ^ k := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply]
    split_ifs
    · exact house_sum_one_le_one_multivariate_polynomial_homogeneous
    · simp [house_sum_zero_multivariate_polynomial_homogeneous_2]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    calc house_sum_multivariate_polynomial_homogeneous_2 (∑ l, (M ^ k) i l * M l j)
        ≤ ∑ _l : n, (Fintype.card n * B) ^ k * B :=
          (house_sum_finsum_le_multivariate_polynomial_homogeneous_2 _ _).trans <| Finset.sum_le_sum fun l _ =>
            (house_sum_mul_le_multivariate_polynomial_homogeneous_2 _ _).trans <|
              mul_le_mul (ih i l) (hB l j) (house_sum_nonneg_multivariate_polynomial_homogeneous_2 _) (by positivity)
      _ = (Fintype.card n * B) ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          ring

private theorem matrix_det_height_bound {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial (Fin 2) (𝓞 F))) {B : ℝ}
    (hB : ∀ i j, house_sum_multivariate_polynomial_homogeneous_2 (M i j) ≤ B) :
    house_sum_multivariate_polynomial_homogeneous_2 M.det ≤ (Fintype.card n).factorial * B ^ Fintype.card n := by
  rw [Matrix.det_apply]
  calc house_sum_multivariate_polynomial_homogeneous_2 (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm n, B ^ Fintype.card n :=
        (house_sum_finsum_le_multivariate_polynomial_homogeneous_2 _ _).trans <| Finset.sum_le_sum fun σ _ =>
          (house_sum_smul_le _ _).trans <| (house_sum_finprod_le _ _).trans <| by
            rw [← Finset.card_univ, ← Finset.prod_const]
            exact Finset.prod_le_prod₀ (fun i _ => house_sum_nonneg_multivariate_polynomial_homogeneous_2 _) fun i _ => hB _ _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

private theorem poly_mod_coeff_height_bound (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) {k i : ℕ} (hk : k ≤ G.natDegree) (hi : i < G.natDegree) :
    house_sum_multivariate_polynomial_homogeneous_2 ((X ^ k %ₘ G).coeff i) ≤
      1 + ∑ l ∈ Finset.range (G.natDegree + 1), house_sum_multivariate_polynomial_homogeneous_2 (G.coeff l) := by
  have hS : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), house_sum_multivariate_polynomial_homogeneous_2 (G.coeff l) :=
    Finset.sum_nonneg fun l _ => house_sum_nonneg_multivariate_polynomial_homogeneous_2 _
  have four_k_eq : house_sum_multivariate_polynomial_homogeneous_2 ((X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).coeff i) ≤ 1 := by
    rw [coeff_X_pow]
    split_ifs
    · exact house_sum_one_le_one_multivariate_polynomial_homogeneous
    · simp [house_sum_zero_multivariate_polynomial_homogeneous_2]
  rcases hk.lt_or_eq with hk | hk
  · rw [(modByMonic_eq_self_iff hG).2 (by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hk)]
    linarith
  · have homogeneous_mul : (X ^ k : (MvPolynomial (Fin 2) (𝓞 F))[X]).degree = G.degree := by
      rw [degree_X_pow, degree_eq_natDegree hG.ne_zero, hk]
    have total_coeff_degree : (X ^ k - G).degree < G.degree := homogeneous_mul ▸
      degree_sub_lt_left homogeneous_mul (monic_X_pow k).ne_zero
        (by rw [(monic_X_pow k).leadingCoeff, hG.leadingCoeff])
    rw [(div_modByMonic_unique 1 (X ^ k - G) hG ⟨by ring, total_coeff_degree⟩).2, coeff_sub, sub_eq_add_neg]
    refine (house_sum_add_le_multivariate_polynomial_homogeneous_2 _ _).trans ?_
    rw [house_sum_neg]
    have := Finset.single_le_sum (f := fun l => house_sum_multivariate_polynomial_homogeneous_2 (G.coeff l))
      (fun l _ => house_sum_nonneg_multivariate_polynomial_homogeneous_2 _) (Finset.mem_range.2 (by omega : i < G.natDegree + 1))
    linarith

private theorem left_mul_matrix_height_bound (G : (MvPolynomial (Fin 2) (𝓞 F))[X])
    (hG : G.Monic) (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    house_sum_multivariate_polynomial_homogeneous_2
        (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) i j) ≤
      1 + ∑ k ∈ Finset.range (G.natDegree + 1), house_sum_multivariate_polynomial_homogeneous_2 (G.coeff k) := by
  have hj : (j : ℕ) + 1 ≤ G.natDegree := j.isLt
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen,
    ← pow_succ', ← AdjoinRoot.mk_X, ← map_pow]
  have h_divisibility_4 : (AdjoinRoot.powerBasis' hG).basis.repr (AdjoinRoot.mk G (X ^ ((j : ℕ) + 1))) i =
      (X ^ ((j : ℕ) + 1) %ₘ G).coeff i :=
    (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk])
  rw [h_divisibility_4]
  exact poly_mod_coeff_height_bound G hG hj i.isLt

end section_block_2

private theorem geometric_sum_bound_root_height_bound_homogenization (N : ℕ) {s B : ℝ} (hs : 1 ≤ s) (hB0 : 0 ≤ B)
    (hB : B ≤ 1 + (N + 1) * s) :
    ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k ≤ ((N + 1) * (N + 2) * s) ^ (N + 1) := by
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  have integral_valued_implies_bounded_denominator : 1 ≤ (N + 1) * (N + 2) * s := by nlinarith
  have hNB : N * B ≤ (N + 1) * (N + 2) * s := by nlinarith
  calc ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k
      ≤ ∑ _k ∈ Finset.range (N + 1), s * ((N + 1) * (N + 2) * s) ^ N :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hNB k).trans
            (pow_le_pow_right₀ integral_valued_implies_bounded_denominator (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))) (by linarith)
    _ = (N + 1) * s * ((N + 1) * (N + 2) * s) ^ N := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ((N + 1) * (N + 2) * s) * ((N + 1) * (N + 2) * s) ^ N :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := (pow_succ' _ _).symm

private theorem log_max_bound_root_height_bound_homogenization {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ degree_bound_formula_root_height_bound_homogenization_3 a N d * (1 + L) := by
  set Q : ℕ := (N + 1) * (N + 2) * (a * N + 1) ^ 2 with q_zero_eq
  set e : ℕ := N * (N + 1) with euler_eval_def
  have hF0 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by rw [q_zero_eq]; positivity
  have hK0 : (0 : ℝ) < ((N.factorial * Q ^ e : ℕ) : ℝ) := by push_cast; positivity
  have hE : 1 ≤ Real.exp L ^ e := one_le_pow₀ (Real.one_le_exp hL)
  have h1 : max 1 x ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e := by
    refine max_le ?_ hx
    have hK1 : (1 : ℝ) ≤ ((N.factorial * Q ^ e : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos N) (by positivity))
    exact one_le_mul_of_one_le_of_one_le hK1 hE
  have h2 : Real.log (max 1 x) ≤ Real.log N.factorial + e * Real.log Q + e * L := by
    calc Real.log (max 1 x) ≤ Real.log (((N.factorial * Q ^ e : ℕ) : ℝ) * Real.exp L ^ e) :=
          Real.log_le_log (lt_max_of_lt_left one_pos) h1
      _ = Real.log N.factorial + e * Real.log Q + e * L := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hF0.ne' (by positivity),
            Real.log_pow, Real.log_pow, Real.log_exp]
  have nonvanishing_log_representation : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ n := fun n => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n + 1 by positivity)
    linarith
  have hfac : Real.log N.factorial ≤ (N : ℝ) * N := by
    have hle : N.factorial ≤ (N + 1) ^ N :=
      (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
    calc Real.log N.factorial ≤ Real.log (((N + 1) ^ N : ℕ) : ℝ) :=
          Real.log_le_log hF0 (by exact_mod_cast hle)
      _ = N * Real.log ((N : ℝ) + 1) := by push_cast; rw [Real.log_pow]
      _ ≤ N * N := mul_le_mul_of_nonneg_left (nonvanishing_log_representation N) (Nat.cast_nonneg N)
  have prime_le_pb : Real.log Q ≤ 2 * (a : ℝ) * N + 2 * N + 1 := by
    have h3 := nonvanishing_log_representation N
    have h4 := nonvanishing_log_representation (N + 1)
    have h5 := nonvanishing_log_representation (a * N)
    rw [q_zero_eq]
    push_cast at h4 h5 ⊢
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have h_a4_ne_zero : Real.log ((N : ℝ) + 2) ≤ N + 1 := by
      rw [show (N : ℝ) + 2 = N + 1 + 1 by ring]
      exact h4
    push_cast
    linarith
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hA : Real.log N.factorial + e * Real.log Q ≤
      (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have := mul_le_mul_of_nonneg_left prime_le_pb he0
    linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_e_eq_n : (e : ℝ) = N * (N + 1) := by rw [euler_eval_def]; push_cast; ring
  have h_basis_ext : (degree_bound_formula_root_height_bound_homogenization_3 a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [h_e_eq_n]
    unfold degree_bound_formula_root_height_bound_homogenization_3
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have h_result_5 : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have reduction_coordinate_height_dichotomy : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [h_basis_ext]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 h_result_5) hL]

theorem house_bound_product_polys :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L →
      monic_homogeneous_coeff_structure a N G → H.natDegree ≤ N →
      (∀ i, (H.coeff i).totalDegree ≤ a * N) →
      (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
      ∀ m, Real.log (max 1 (house (((bivariate_norm G H).coeff m : 𝓞 F) : F))) ≤ degree_bound_formula_root_height_bound_homogenization_3 a
        N d * (1 + L) := by
  intro a N d F _ _ _ G H L hL hG hHN h_property bound_result_2 hHL m
  have g_le_n : G.natDegree = N := hG.natDegree_eq
  set s : ℝ := ((a * N + 1) ^ 2 : ℕ) * Real.exp L with h_s_def
  have hs : 1 ≤ s := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) (Real.one_le_exp hL)
  have h_continuous_on_2 k : house_sum_multivariate_polynomial_homogeneous_2 (G.coeff k) ≤ s :=
    house_sum_bound_degree_log _ (coeff_total_degree_bound_root_height_bound_homogenization hG k) (bound_result_2 k)
  have h_continuous_on k : house_sum_multivariate_polynomial_homogeneous_2 (H.coeff k) ≤ s := house_sum_bound_degree_log _ (h_property k) (hHL k)
  set B : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), house_sum_multivariate_polynomial_homogeneous_2 (G.coeff k)
  have hB0 : 0 ≤ B :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => house_sum_nonneg_multivariate_polynomial_homogeneous_2 _)
  have b_le_g_sub_u : B ≤ 1 + (N + 1) * s := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) fun k _ => h_continuous_on_2 k
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h
    linarith
  let P := AdjoinRoot.powerBasis' hG.monic
  have hcard : Fintype.card (Fin P.dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, g_le_n]
  have hM i j : house_sum_multivariate_polynomial_homogeneous_2 (Algebra.leftMulMatrix P.basis (AdjoinRoot.root G) i j) ≤ B := by
    simpa only [g_le_n] using left_mul_matrix_height_bound G hG.monic i j
  have hP i j : house_sum_multivariate_polynomial_homogeneous_2 (Algebra.leftMulMatrix P.basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k := by
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, aeval_eq_sum_range' (Nat.lt_succ_of_le hHN),
      Matrix.sum_apply]
    refine (house_sum_finsum_le_multivariate_polynomial_homogeneous_2 _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (house_sum_mul_le_multivariate_polynomial_homogeneous_2 _ _).trans
      (mul_le_mul (h_continuous_on k) ?_ (house_sum_nonneg_multivariate_polynomial_homogeneous_2 _) (by positivity))
    simpa only [hcard] using matrix_power_height_bound_root_height_bound_homogenization _ hB0 hM k i j
  have det_bound_divisibility : house_sum_multivariate_polynomial_homogeneous_2 (bivariate_norm G H) ≤
      N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N := by
    simpa only [hcard, bivariate_norm, ← Algebra.norm_eq_matrix_det] using
      matrix_det_height_bound _ hP
  refine log_max_bound_root_height_bound_homogenization a N d hL ?_
  calc house (((bivariate_norm G H).coeff m : 𝓞 F) : F)
      ≤ N.factorial * (∑ k ∈ Finset.range (N + 1), s * (N * B) ^ k) ^ N :=
        (house_coeff_le_house_sum_multivariate_polynomial_homogeneous_2 _ m).trans det_bound_divisibility
    _ ≤ N.factorial * (((N + 1) * (N + 2) * s) ^ (N + 1)) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (geometric_sum_bound_root_height_bound_homogenization N hs hB0 b_le_g_sub_u) N) (by positivity)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * s =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          rw [h_s_def]
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        norm_cast

end multivariate_polynomial_homogeneous.heights_valuations_kahler
