import Proofs.house_norm_bounds

namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open D NumberField Polynomial

def hilbert_polynomial_base (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

private theorem log_upper_bound_factorial_exp {x L : ℝ} (a N d : ℕ) (hL : 0 ≤ L)
    (hx : x ≤ ((N.factorial * ((N + 1) * (N + 2) * (a * N + 1) ^ 2) ^ (N * (N + 1)) : ℕ) : ℝ) *
      Real.exp L ^ (N * (N + 1))) :
    Real.log (max 1 x) ≤ hilbert_polynomial_base a N d * (1 + L) := by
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
  have h_basis_ext : (hilbert_polynomial_base a N d : ℝ) = ((N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1)) +
      ((N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1) := by
    rw [h_e_eq_n]
    unfold hilbert_polynomial_base
    push_cast
    ring
  have hR : (0 : ℝ) ≤ (N + 1) * (2 * (a : ℝ) * N + 2 * N + 1) + 2 * N + 1 := by positivity
  have h_result_12 : (e : ℝ) ≤ (N : ℝ) * N + e * (2 * (a : ℝ) * N + 2 * N + 1) := by
    have reduction_coordinate_height_dichotomy : (0 : ℝ) ≤ e * (2 * (a : ℝ) * N + 2 * N) := by positivity
    nlinarith
  rw [h_basis_ext]
  nlinarith [mul_nonneg hR hL, mul_nonneg (sub_nonneg.2 h_result_12) hL]

theorem opaque_theorem_7 : resultant_height_bound_statement hilbert_polynomial_base := by
  intro a N d F _ _ _ G H L hL hG hHN h_property bound_result hHL m
  have measurable_g : G.Monic := hG.monic
  have g_le_n : G.natDegree = N := hG.deg
  have hs1 : (1 : ℝ) ≤ ((a * N + 1) ^ 2 : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have fourier_parity : 1 ≤ Real.exp L := Real.one_le_exp hL
  have h_continuous_on_2 : ∀ k, total_house (G.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    height_bound_via_house _ (hG.coeff_total_degree_bound_root_height_bounds_3 k) (bound_result k)
  have h_continuous_on : ∀ k, total_house (H.coeff k) ≤ ((a * N + 1) ^ 2 : ℕ) * Real.exp L := fun k =>
    height_bound_via_house _ (h_property k) (hHL k)
  obtain ⟨B, b_def⟩ : ∃ B : ℝ, B = 1 + ∑ k ∈ Finset.range (N + 1), total_house (G.coeff k) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [b_def]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => iterated_house_nonneg _)
  have b_le_g_sub_u : B ≤ 1 + (N + 1) * (((a * N + 1) ^ 2 : ℕ) * Real.exp L) := by
    have h := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun k _ => h_continuous_on_2 k)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    push_cast at h ⊢
    rw [b_def]
    linarith
  have hM : ∀ i j, total_house
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' measurable_g).basis (AdjoinRoot.root G) i j) ≤ B := by
    intro i j
    rw [b_def, ← g_le_n]
    exact left_mul_matrix_coeff_bound G measurable_g i j
  have hcard : Fintype.card (Fin (AdjoinRoot.powerBasis' measurable_g).dim) = N := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim, g_le_n]
  have hP : ∀ i j, total_house
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' measurable_g).basis (AdjoinRoot.mk G H) i j) ≤
      ∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k := by
    intro i j
    rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply,
      Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hHN), Matrix.sum_apply]
    refine (house_sum_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (house_norm_mul_le_root_height_bounds_3 _ _).trans (mul_le_mul (h_continuous_on k) ?_ (iterated_house_nonneg _) (by positivity))
    have h := house_norm_matrix_pow_le _ hB0 hM k i j
    rwa [hcard] at h
  have det_bound_divisibility : total_house (resultant_norm_root_height_bounds_3 G H) ≤ N.factorial *
      (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := by
    have h := house_norm_det_le _ hP
    rw [hcard, ← Algebra.norm_eq_matrix_det] at h
    exact h
  have hsum := geometric_sum_power_bound N hs1 fourier_parity hB0 b_le_g_sub_u
  refine log_upper_bound_factorial_exp a N d hL ?_
  calc house (((resultant_norm_root_height_bounds_3 G H).coeff m : 𝓞 F) : F) ≤ total_house (resultant_norm_root_height_bounds_3 G H) := house_coeff_le_house_norm _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := det_bound_divisibility
    _ ≤ N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)
    _ = _ := by
        have hq : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L =
            (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) * Real.exp L := by
          push_cast
          ring
        rw [← pow_mul', hq, mul_pow, ← mul_assoc]
        congr 1
        norm_cast

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
