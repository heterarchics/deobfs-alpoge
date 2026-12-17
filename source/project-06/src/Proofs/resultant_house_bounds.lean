import Proofs.house_norm_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial bounded_height_framework.D

variable {F : Type} [Field F] [NumberField F]

theorem resultant_coefficient_house_bound {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : monic_homogeneous_degree_structure a N G) (hHN : H.natDegree ≤ N) (h_property : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (bound_result : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    house (((resultant_norm_root_height_bounds_3 G H).coeff m : 𝓞 F) : F) ≤
      N.factorial * (((N + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) * Real.exp L) ^ (N + 1)) ^ N := by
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
  calc house (((resultant_norm_root_height_bounds_3 G H).coeff m : 𝓞 F) : F) ≤ total_house (resultant_norm_root_height_bounds_3 G H) := house_coeff_le_house_norm _ m
    _ ≤ N.factorial *
        (∑ k ∈ Finset.range (N + 1), ((a * N + 1) ^ 2 : ℕ) * Real.exp L * (N * B) ^ k) ^ N := det_bound_divisibility
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hsum N) (Nat.cast_nonneg _)
        exact Finset.sum_nonneg fun k _ =>
          mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) _)

theorem resultant_coefficient_log_house_bound {a N : ℕ} {G H : (MvPolynomial (Fin 2) (𝓞 F))[X]} {L : ℝ} (hL : 0 ≤ L)
    (hG : monic_homogeneous_degree_structure a N G) (hHN : H.natDegree ≤ N) (h_property : ∀ i, (H.coeff i).totalDegree ≤ a * N)
    (bound_result : ∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L)
    (hHL : ∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house (((resultant_norm_root_height_bounds_3 G H).coeff m : 𝓞 F) : F))) ≤
      N * (N + 2) * ((((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) + L) := by
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  have hQe : ((N : ℝ) + 1) * (N + 2) * ((a * N + 1) ^ 2 : ℕ) = Q := by
    rw [hQ]
    push_cast
    ring
  have h := resultant_coefficient_house_bound hL hG hHN h_property bound_result hHL m
  rw [hQe] at h
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_sign_map : (N : ℝ) ≤ Q := by
    rw [hQ]
    have : N ≤ (N + 1) * (N + 2) * (a * N + 1) ^ 2 := by
      have h1 : 1 ≤ (N + 2) * (a * N + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc N ≤ N + 1 := Nat.le_succ N
        _ = (N + 1) * 1 := (mul_one _).symm
        _ ≤ (N + 1) * ((N + 2) * (a * N + 1) ^ 2) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    exact_mod_cast this
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by
    rw [hQ]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have fourier_parity : 1 ≤ Real.exp L := Real.one_le_exp hL
  set Y : ℝ := Q * Real.exp L with hY
  have h_r_bound_le_qy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le h_q_plus_one_bound fourier_parity
  have h_card_bijection : (N : ℝ) ≤ Y := h_sign_map.trans (le_mul_of_one_le_right (by linarith) fourier_parity)
  have hfac : (N.factorial : ℝ) ≤ Y ^ N := by
    have h1 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    exact h1.trans (pow_le_pow_left₀ valuation_bound_submodule_2 h_card_bijection N)
  have hbound : house (((resultant_norm_root_height_bounds_3 G H).coeff m : 𝓞 F) : F) ≤ Y ^ (N * (N + 2)) := by
    refine h.trans ?_
    calc (N.factorial : ℝ) * (Y ^ (N + 1)) ^ N ≤ Y ^ N * (Y ^ (N + 1)) ^ N :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = Y ^ (N * (N + 2)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hmax : max 1 (house (((resultant_norm_root_height_bounds_3 G H).coeff m : 𝓞 F) : F)) ≤ Y ^ (N * (N + 2)) :=
    max_le (one_le_pow₀ h_r_bound_le_qy) hbound
  have h_log_eq : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (max 1 (house (((resultant_norm_root_height_bounds_3 G H).coeff m : 𝓞 F) : F))) ≤ Real.log (Y ^ (N * (N + 2))) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hmax
    _ = N * (N + 2) * (Real.log Q + L) := by
        rw [Real.log_pow, hY, Real.log_mul (by linarith) (Real.exp_pos L).ne', Real.log_exp]
        push_cast
        ring
    _ ≤ N * (N + 2) * (Q + L) := by
        have : (0 : ℝ) ≤ N * (N + 2) := by positivity
        nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski
