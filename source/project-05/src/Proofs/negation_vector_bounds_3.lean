import Proofs.parametrization_transfer

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

variable [size_bound_class]

namespace negation_vector_bounds

theorem negation_vector_at_zero_is_zero : negation_vector 0 = 0 := by simp [negation_vector]

theorem opaque_function_log_bound (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    negation_vector (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have term_qmixkq : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have nonvanishing_log_representation : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : negation_vector (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem sz_and_ratio_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (hL : good_state_structure ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ size_bound_class.sz k ∧ 2 / (size_bound_class.sz k : ℝ) ≤ inverse_twelve_k_sq k / k ∧ inverse_twelve_k_sq k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((block_count_with_ceil (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ inverse_twelve_k_sq k / k * size_bound_class.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have k_at_least_three : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : inverse_twelve_k_sq k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold inverse_twelve_k_sq; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h_sq_le_pow4 : 24 * (k:ℝ) ^ 3 ≤ size_bound_class.sz k := by exact_mod_cast (show 24 * k ^ 3 ≤ size_bound_class.sz k by have := size_bound_class.sigma_tendsto_at_top k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem opaque_zero_le_t_minus_invR_times_J {t R J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (ht : 1 / R ≤ t) : negation_vector 0 ≤ (t - 1 / R) * J := by
  rw [negation_vector_at_zero_is_zero]; exact mul_nonneg (by linarith) left_kernel_of_one_minus_eps

theorem a_le_t_minus_invR_times_J {a τ t e R J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) left_kernel_of_one_minus_eps
  linarith

theorem a_le_t_minus_invR_times_J_t_eq_one {a t R J : ℝ} (ht : t = 1) (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 left_kernel_of_one_minus_eps
  nlinarith

theorem two_a_le_t_minus_invR_times_J {a t R J : ℝ} (ht : t = 1) (left_kernel_of_one_minus_eps : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 left_kernel_of_one_minus_eps
  nlinarith

theorem a_le_t_minus_invR_times_J_general {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (tower_height_le_j : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) tower_height_le_j hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem a_le_t_minus_invR_times_J_with_Q {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (tower_height_le_j : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have h_r_nonneg : 0 < R := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left j_squared_eq_neg_one h_r_nonneg hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem Q_times_opaque_zero_le_J {Q J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) : Q * negation_vector 0 ≤ J := by rw [negation_vector_at_zero_is_zero, mul_zero]; exact left_kernel_of_one_minus_eps

theorem Q_a_le_J {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (left_kernel_of_one_minus_eps : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem bound_qa_le_j_negation_vector_bounds_3 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (left_kernel_of_one_minus_eps : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h_r_nonneg : 0 < R := by linarith
  have j_squared_eq_neg_one : 0 ≤ J := by nlinarith
  have h_q_pos : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ h_q_pos h_r_nonneg]; nlinarith
  have h_coeff_eq_11 : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 j_squared_eq_neg_one
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left j_squared_eq_neg_one (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have reduction_coordinate_height_dichotomy : Q * R ≤ J := by nlinarith
  nlinarith

end negation_vector_bounds

end bounded_height_framework.hilbert_nullstellensatz_core.transcendence_size_parameter
