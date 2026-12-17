module
public import Proofs.interpolated_penalty

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

open additive_combinatorics_sieve.iterate_step_gap_bounds

def shifted_gamma_plus_two (γ e : ℝ) : ℕ := rounded_gamma_over_4e γ e + 2

def quadratic_index_weight (γ e : ℝ) (i : ℕ) : ℝ := (shifted_gamma_plus_two γ e : ℝ) ^ 2 - ((i : ℝ) + 1 / 2) ^ 2

def normalized_gamma_factor (γ e : ℝ) : ℝ := 1 - 1 / (2 * (shifted_gamma_plus_two γ e : ℝ) ^ 2)

namespace gamma_sequence_quadratic_weight

theorem max_sub_inequality {a b : ℝ} (h : b ≤ a) : max a 0 - max b 0 ≤ a - b := by
  have h1 : max a 0 ≤ max b 0 + (a - b) :=
    max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])
  linarith

theorem recursive_gamma_sequence_step (γ e : ℝ) (N : ℕ) : fold_list γ e (N + 1) = scaled_length γ e (fold_list γ e N) :=
  Function.iterate_succ_apply' (scaled_length γ e) N 0

theorem gamma_sequence_difference_bound {γ e : ℝ} {om subspace_membership_implies_domain : ℕ → ℝ} (h : om ≤ subspace_membership_implies_domain) (i : ℕ) :
    scaled_length γ e subspace_membership_implies_domain i - scaled_length γ e om i ≤
      ((subspace_membership_implies_domain (i - 1) - om (i - 1)) + 2 * (subspace_membership_implies_domain i - om i) + (subspace_membership_implies_domain (i + 1) - om (i + 1))) / 4 := by
  have hp : fin_pred γ subspace_membership_implies_domain i - fin_pred γ om i = subspace_membership_implies_domain (i - 1) - om (i - 1) := by
    unfold fin_pred
    split_ifs with hi
    · subst hi
      simp
    · rfl
  have hX : scaled_error_bound_gamma γ e subspace_membership_implies_domain i - scaled_error_bound_gamma γ e om i ≤ ((subspace_membership_implies_domain (i - 1) - om (i - 1)) + (subspace_membership_implies_domain i - om i)) / 2 := by
    unfold scaled_error_bound_gamma
    have h1 := h i
    have h2 := h (i - 1)
    have := max_sub_inequality (a := (fin_pred γ subspace_membership_implies_domain i + subspace_membership_implies_domain i) / 2 - e) (b := (fin_pred γ om i + om i) / 2 - e)
      (by linarith)
    linarith
  have hY : error_bound_no_gamma e subspace_membership_implies_domain i - error_bound_no_gamma e om i ≤ ((subspace_membership_implies_domain i - om i) + (subspace_membership_implies_domain (i + 1) - om (i + 1))) / 2 := by
    unfold error_bound_no_gamma
    have h1 := h i
    have h2 := h (i + 1)
    have := max_sub_inequality (a := (subspace_membership_implies_domain i + subspace_membership_implies_domain (i + 1)) / 2 - e) (b := (om i + om (i + 1)) / 2 - e)
      (by linarith)
    linarith
  unfold scaled_length
  linarith

theorem shifted_gamma_unfold (γ e : ℝ) : (shifted_gamma_plus_two γ e : ℝ) = rounded_gamma_over_4e γ e + 2 := by
  simp only [shifted_gamma_plus_two, Nat.cast_add, Nat.cast_ofNat]

theorem quadratic_weight_upper_bound (γ e : ℝ) (i : ℕ) : quadratic_index_weight γ e i ≤ (shifted_gamma_plus_two γ e : ℝ) ^ 2 := by
  simp only [quadratic_index_weight]
  nlinarith [sq_nonneg ((i : ℝ) + 1 / 2)]

theorem quadratic_weight_nonneg {γ e : ℝ} {i : ℕ} (hi : i ≤ rounded_gamma_over_4e γ e + 1) : 0 ≤ quadratic_index_weight γ e i := by
  simp only [quadratic_index_weight, shifted_gamma_unfold]
  have hi' : (i : ℝ) ≤ rounded_gamma_over_4e γ e + 1 := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ rounded_gamma_over_4e γ e + 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ rounded_gamma_over_4e γ e + 2)]

theorem quadratic_weight_lower_bound {γ e : ℝ} {i : ℕ} (hi : i ≤ rounded_gamma_over_4e γ e) : 1 ≤ quadratic_index_weight γ e i := by
  simp only [quadratic_index_weight, shifted_gamma_unfold]
  have hi' : (i : ℝ) ≤ rounded_gamma_over_4e γ e := by exact_mod_cast hi
  have h1 : (i : ℝ) + 1 / 2 ≤ rounded_gamma_over_4e γ e + 1 / 2 := by linarith
  have h2 : (0 : ℝ) ≤ (i : ℝ) + 1 / 2 := by positivity
  have h0 : (0 : ℝ) ≤ rounded_gamma_over_4e γ e := by positivity
  nlinarith [mul_le_mul h1 h1 h2 (by positivity : (0 : ℝ) ≤ rounded_gamma_over_4e γ e + 1 / 2)]

theorem tridiagonal_recurrence_identity (γ e : ℝ) (i : ℕ) :
    (quadratic_index_weight γ e (i - 1) + 2 * quadratic_index_weight γ e i + quadratic_index_weight γ e (i + 1)) / 4 =
      quadratic_index_weight γ e i - 1 / 2 := by
  rcases i with _ | i
  · simp only [quadratic_index_weight, zero_tsub, zero_add, Nat.cast_zero, Nat.cast_one]
    ring
  · simp only [quadratic_index_weight, Nat.add_sub_cancel]
    push_cast
    ring

theorem nonneg_gamma_sequence_quadratic_weight (γ e : ℝ) : 0 ≤ normalized_gamma_factor γ e := by
  simp only [normalized_gamma_factor, shifted_gamma_unfold]
  have h0 : (0 : ℝ) ≤ rounded_gamma_over_4e γ e := by positivity
  have : 1 / (2 * ((rounded_gamma_over_4e γ e : ℝ) + 2) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

theorem lower_bound_via (γ e : ℝ) (i : ℕ) :
    quadratic_index_weight γ e i - 1 / 2 ≤ normalized_gamma_factor γ e * quadratic_index_weight γ e i := by
  have hM : 0 < (shifted_gamma_plus_two γ e : ℝ) ^ 2 := by
    rw [shifted_gamma_unfold]
    positivity
  have hle := quadratic_weight_upper_bound γ e i
  have eval_homogeneous_division_equivalence : quadratic_index_weight γ e i / (2 * (shifted_gamma_plus_two γ e : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have heq : normalized_gamma_factor γ e * quadratic_index_weight γ e i =
      quadratic_index_weight γ e i - quadratic_index_weight γ e i / (2 * (shifted_gamma_plus_two γ e : ℝ) ^ 2) := by
    simp only [normalized_gamma_factor]
    ring
  linarith

theorem approximation_error_bound_gamma_sequence_quadratic_weight {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) :
    ∀ i : ℕ, i ≤ rounded_gamma_over_4e γ e + 1 →
      linear_interpolation_of_penalty γ e i - fold_list γ e n i ≤ γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e i := by
  have hK : 0 ≤ γ ^ 2 / (8 * e) := div_nonneg (sq_nonneg γ) (by positivity)
  have hρ := nonneg_gamma_sequence_quadratic_weight γ e
  induction n with
  | zero =>
    intro i hi
    by_cases hib : rounded_gamma_over_4e γ e ≤ i
    · rw [interpolated_penalty_vanishes_beyond_rounded hib, vanishes_depth_threshold_counting hγ he 0 hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ 0)) (quadratic_weight_nonneg hi)
    · push_neg at hib
      have h_defect_zero : fold_list γ e 0 i = 0 := rfl
      rw [h_defect_zero, sub_zero, pow_zero, mul_one]
      have hsq := upper_bound_depth_threshold_counting_3 hγ he i
      have hm : max (γ - 4 * e * i) 0 ≤ γ := max_le (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hγ
      have exponential_inverse_for_level_two : (max (γ - 4 * e * i) 0) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (le_max_right _ _) hm 2
      have hfix : linear_interpolation_of_penalty γ e i ≤ γ ^ 2 / (8 * e) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact le_trans hfix (le_mul_of_one_le_right hK (quadratic_weight_lower_bound hib.le))
  | succ n ih =>
    intro i hi
    by_cases hib : rounded_gamma_over_4e γ e ≤ i
    · rw [interpolated_penalty_vanishes_beyond_rounded hib, vanishes_depth_threshold_counting hγ he (n + 1) hib, sub_self]
      exact mul_nonneg (mul_nonneg hK (pow_nonneg hρ _)) (quadratic_weight_nonneg hi)
    · push_neg at hib
      have ht := gamma_sequence_difference_bound (γ := γ) (e := e) (le_depth_threshold_counting hγ he n) i
      rw [idempotent_depth_threshold_counting hγ he] at ht
      rw [recursive_gamma_sequence_step]
      have h1 := ih (i - 1) (by omega)
      have h2 := ih i (by omega)
      have h3 := ih (i + 1) (by omega)
      have hm := tridiagonal_recurrence_identity γ e i
      have hr := lower_bound_via γ e i
      have div_nonneg_2 : 0 ≤ γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ n := mul_nonneg hK (pow_nonneg hρ n)
      calc linear_interpolation_of_penalty γ e i - scaled_length γ e (fold_list γ e n) i
          ≤ ((linear_interpolation_of_penalty γ e (i - 1) - fold_list γ e n (i - 1)) + 2 * (linear_interpolation_of_penalty γ e i - fold_list γ e n i) +
              (linear_interpolation_of_penalty γ e (i + 1) - fold_list γ e n (i + 1))) / 4 := ht
        _ ≤ (γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e (i - 1) +
              2 * (γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e i) +
              γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e (i + 1)) / 4 := by linarith
        _ = γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ n *
              ((quadratic_index_weight γ e (i - 1) + 2 * quadratic_index_weight γ e i + quadratic_index_weight γ e (i + 1)) / 4) := by ring
        _ = γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ n * (quadratic_index_weight γ e i - 1 / 2) := by rw [hm]
        _ ≤ γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ n * (normalized_gamma_factor γ e * quadratic_index_weight γ e i) :=
            mul_le_mul_of_nonneg_left hr div_nonneg_2
        _ = γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ (n + 1) * quadratic_index_weight γ e i := by ring

end gamma_sequence_quadratic_weight

open gamma_sequence_quadratic_weight

theorem approximation_error_bound_restricted {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (n : ℕ) {i : ℕ}
    (hi : i ≤ rounded_gamma_over_4e γ e) :
    linear_interpolation_of_penalty γ e i - fold_list γ e n i ≤ γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e i :=
  approximation_error_bound_gamma_sequence_quadratic_weight hγ he n i (by omega)

def iterative_update_exists_gamma (B : ℕ) : ℕ := ⌈2 * ((B : ℝ) + 4) ^ 2 * Real.log (24 * ((B : ℝ) + 4) ^ 4)⌉₊

namespace gamma_sequence_quadratic_weight

theorem power_decay {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_diag_bound_2 : 0 ≤ γ)
    (gamma_in_basis : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : iterative_update_exists_gamma B ≤ n) :
    normalized_gamma_factor γ e ^ n ≤ (24 * ((B : ℝ) + 4) ^ 4)⁻¹ := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  set N : ℝ := (shifted_gamma_plus_two γ e : ℝ) with card_def_2
  have h_sc_reaches : N = rounded_gamma_over_4e γ e + 2 := shifted_gamma_unfold γ e
  have hb : (rounded_gamma_over_4e γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold rounded_gamma_over_4e
    exact Nat.floor_le (by have := div_nonneg h_diag_bound_2 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have valuation_bound_submodule_2 : 0 < N := by rw [h_sc_reaches]; positivity
  have scalar_point_eq_zero : N ≤ P := by rw [h_sc_reaches, hP]; linarith
  have h_n_sq_le_p_sq : N ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) scalar_point_eq_zero 2
  set x : ℝ := 1 / (2 * N ^ 2) with hx
  have h_divisibility_4 : 0 < 2 * N ^ 2 := mul_pos two_pos (pow_pos valuation_bound_submodule_2 2)
  have hx0 : 0 < x := by rw [hx]; exact div_pos one_pos h_divisibility_4
  have hρ : normalized_gamma_factor γ e = 1 - x := by simp only [normalized_gamma_factor, hx, card_def_2]
  have h_delta_bound_3 : 0 ≤ 1 - x := hρ ▸ nonneg_gamma_sequence_quadratic_weight γ e
  have h_theta_bound : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have house_pow_le_pow_house : (1 - x) ^ n ≤ Real.exp (-x) ^ n := pow_le_pow_left₀ h_delta_bound_3 h_theta_bound n
  rw [← Real.exp_nat_mul] at house_pow_le_pow_house
  have h_fourth_chosen : (1 : ℝ) ≤ 24 * P ^ 4 := by
    have : (1 : ℝ) ≤ P ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have l_pos : 0 ≤ Real.log (24 * P ^ 4) := Real.log_nonneg h_fourth_chosen
  have hr : 2 * P ^ 2 * Real.log (24 * P ^ 4) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (2 * P ^ 2 * Real.log (24 * P ^ 4))
    have h2 : (iterative_update_exists_gamma B : ℝ) ≤ n := by exact_mod_cast hn
    unfold iterative_update_exists_gamma at h2
    rw [← hP] at h2
    linarith
  have hL : Real.log (24 * P ^ 4) ≤ n * x := by
    rw [hx, mul_one_div, le_div_iff₀ h_divisibility_4]
    nlinarith [mul_le_mul_of_nonneg_left h_n_sq_le_p_sq l_pos]
  have exp_nilpotent_intertiner : Real.exp (n * -x) ≤ Real.exp (-Real.log (24 * P ^ 4)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at exp_nilpotent_intertiner
  rw [hρ]
  exact le_trans house_pow_le_pow_house exp_nilpotent_intertiner

theorem sum_of_bound {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_diag_bound_2 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (gamma_in_basis : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : iterative_update_exists_gamma B ≤ n) {i : ℕ}
    (hi : i ≤ rounded_gamma_over_4e γ e) :
    γ ^ 2 * normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e i ≤ e ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  set P : ℝ := (B : ℝ) + 4 with hP
  have hq_inv : 0 < P := by rw [hP]; positivity
  have hR := power_decay hB he h_diag_bound_2 gamma_in_basis hn
  rw [← hP] at hR
  have phi_bound : 0 ≤ quadratic_index_weight γ e i := quadratic_weight_nonneg (by omega)
  have hb : (rounded_gamma_over_4e γ e : ℝ) ≤ γ / (4 * e) + 1 / 2 := by
    unfold rounded_gamma_over_4e
    exact Nat.floor_le (by have := div_nonneg h_diag_bound_2 (by positivity : (0 : ℝ) ≤ 4 * e); linarith)
  have scalar_point_eq_zero : (shifted_gamma_plus_two γ e : ℝ) ≤ P := by rw [shifted_gamma_unfold, hP]; linarith
  have aeval_commutes_phi : quadratic_index_weight γ e i ≤ P ^ 2 :=
    le_trans (quadratic_weight_upper_bound γ e i) (pow_le_pow_left₀ (by positivity) scalar_point_eq_zero 2)
  have s1 : γ ^ 2 * normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e i ≤ γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR (sq_nonneg γ)) aeval_commutes_phi phi_bound (by positivity)
  have s2 : γ ^ 2 * (24 * P ^ 4)⁻¹ * P ^ 2 = γ ^ 2 / (24 * P ^ 2) := by
    field_simp
  have e2_intertwining : e ^ 2 = 1 / (2 * (B : ℝ) + 2) ^ 2 := by rw [he, div_pow, one_pow]
  have cancellation_mod_three : γ ^ 2 / (24 * P ^ 2) ≤ e ^ 2 := by
    rw [e2_intertwining, div_le_div_iff₀ (by positivity) (by positivity)]
    have bounded_shift : γ ^ 2 ≤ 49 / 9 := by nlinarith
    have card_lower_bound_3 : (2 * (B : ℝ) + 2) ^ 2 ≤ 4 * P ^ 2 := by rw [hP]; nlinarith
    have := mul_le_mul_of_nonneg_right bounded_shift (sq_nonneg (2 * (B : ℝ) + 2))
    nlinarith [sq_nonneg P]
  linarith

end gamma_sequence_quadratic_weight

theorem two_sided_bound_depth_threshold_counting {B : ℕ} (hB : 2 ≤ B) {e γ : ℝ} (he : e = 1 / (2 * B + 2)) (h_diag_bound_2 : 0 ≤ γ)
    (hγ : γ ≤ 7 / 3) (gamma_in_basis : γ / (4 * e) ≤ ((B : ℝ) + 5) / 2) {n : ℕ} (hn : iterative_update_exists_gamma B ≤ n) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2) - e) 0) ^ 2 ≤ 8 * e * fold_list γ e n i ∧
      8 * e * fold_list γ e n i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  have he0 : 0 < e := by rw [he]; positivity
  have h_nonneg_33 : 0 ≤ fold_list γ e n i := nonneg_depth_threshold_counting_3 γ e n i
  refine ⟨?_, le_trans (mul_le_mul_of_nonneg_left (le_depth_threshold_counting h_diag_bound_2 he0 n i) (by positivity))
    (upper_bound_depth_threshold_counting_3 h_diag_bound_2 he0 i)⟩
  have hsq := lower_bound_depth_threshold_counting h_diag_bound_2 he0 i
  by_cases hae : γ - 4 * e * (i + 1 / 2) - e ≤ 0
  · rw [max_eq_right hae]
    nlinarith
  · push_neg at hae
    have ha : 0 ≤ γ - 4 * e * (i + 1 / 2) := by linarith
    rw [max_eq_left hae.le]
    rw [max_eq_left ha] at hsq
    by_cases hib : i ≤ rounded_gamma_over_4e γ e
    · have hr := approximation_error_bound_restricted h_diag_bound_2 he0 n hib
      have h_sq_bound_2 := sum_of_bound hB he h_diag_bound_2 hγ gamma_in_basis hn hib
      have h_field_simplify_eq : 8 * e * (γ ^ 2 / (8 * e)) = γ ^ 2 := by field_simp
      have z_sub_x_ne_zero : 8 * e * (linear_interpolation_of_penalty γ e i - fold_list γ e n i) ≤
          γ ^ 2 * normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e i := by
        calc 8 * e * (linear_interpolation_of_penalty γ e i - fold_list γ e n i)
            ≤ 8 * e * (γ ^ 2 / (8 * e) * normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e i) :=
              mul_le_mul_of_nonneg_left hr (by positivity)
          _ = 8 * e * (γ ^ 2 / (8 * e)) * (normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e i) := by ring
          _ = γ ^ 2 * normalized_gamma_factor γ e ^ n * quadratic_index_weight γ e i := by rw [h_field_simplify_eq]; ring
      nlinarith [mul_nonneg he0.le hae.le]
    · push_neg at hib
      rw [interpolated_penalty_vanishes_beyond_rounded hib.le, mul_zero] at hsq
      nlinarith

end additive_combinatorics_sieve.CoefficientData
