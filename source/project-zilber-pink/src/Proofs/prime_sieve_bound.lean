module
public import Proofs.additive_sieve_approximation
public import Proofs.prime_sum_log_bound_2
public import Proofs.prime_log_sum_bound
public import Proofs.smooth_cutoff_kernel_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

namespace additive_combinatorics_sieve

open Real Filter

theorem prime_sum_iic_eq_ioc (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := by
  congr 1

theorem prime_log_weighted_sum_comparison_bound {x x' Z : ℝ} {m : ℕ} (hx : 1 ≤ x) (P_holds_for_algebra_map : √x ≤ m) (hms : (m : ℝ) < √x + 1)
    (one_point_weighted_sum_probabilistic_independence_bounds : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (integrated_cutoff_function (x / p) / x - integrated_cutoff_function (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (integrated_cutoff_function ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          integrated_cutoff_function (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have homogeneous_component_preserved_under_move := prime_sum_kappa_difference_bound (κ := integrated_cutoff_function)
    (fun y₀ y₁ h₀ h₁ => f_over_y_lipschitz_in_log h₀ h₁) hx0 hlo hhi one_point_weighted_sum_probabilistic_independence_bounds
  rw [prime_sum_iic_eq_ioc, prime_sum_iic_eq_ioc, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) homogeneous_component_preserved_under_move
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg p)
  rw [abs_sub_comm]
  exact le_trans (le_of_eq (by ring)) (le_abs_self _)

theorem galois_is_galois_instance : main_theorem_statement_additive_combinatorics_sieve := by
  unfold main_theorem_statement_additive_combinatorics_sieve prime_sum_log_difference_bound
  intro hW hH h_span_ideal hC hR δ hδ
  obtain ⟨c, c', c_i_in_E, cH, hc, C, analytic_bound⟩ := prime_sum_log_bound_additive_combinatorics_sieve hW hH h_span_ideal hC hR
  obtain ⟨D, m₀, hP⟩ := logarithmic_bound_existence_additive_combinatorics_sieve c c' c_i_in_E cH hc
  have hb : 0 < 1 / 2 - δ := by linarith
  have nonvanishing_log_representation := (isLittleO_log_rpow_rpow_atTop ((2 * c + 4 : ℕ) : ℝ) hb).bound one_pos
  refine ⟨(|C| + 96) * |D| ^ (2 * c + 4), ?_⟩
  filter_upwards [nonvanishing_log_representation, eventually_ge_atTop (max 4 ((m₀ : ℝ) ^ 2))] with x hxl hx
  have h_x_le_shift : 4 ≤ x := le_trans (le_max_left _ _) hx
  have h_m0_sq_le_x : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have pfaffian_as_determinant_of_submatrix : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt h_x_le_shift
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have P_holds_for_algebra_map : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have h_deriv_on_ratfunc : (m : ℝ) ≤ x := by nlinarith
  have h_x_le_m_sq : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have find_min_le : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt h_m0_sq_le_x
    exact_mod_cast h.trans P_holds_for_algebra_map
  obtain ⟨P, h_bound_42⟩ := hP m find_min_le
  have vr_ge_two : 2 ≤ Real.exp (P.L * P.g.η) := P.exp_lower_bound
  have exp_pos_3 : 0 < Real.exp (P.L * P.g.η) := exp_pos _
  have jac_det_field : 1 ≤ (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2, ?_, (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2, le_rfl, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 vr_ge_two) (sq_nonneg (m : ℝ))]
  have homogeneous_component_preserved_under_move := prime_log_weighted_sum_comparison_bound (x' := Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) (by linarith) P_holds_for_algebra_map hms jac_det_field
  have hat := analytic_bound m P
  have log_bound_2 : (P.L : ℝ) * P.g.η ≤ log (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x) := by
    have h : Real.exp (P.L * P.g.η) ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x := by
      rw [le_div_iff₀ hx0]
      exact mul_le_mul_of_nonneg_left h_x_le_m_sq exp_pos_3.le
    calc (P.L : ℝ) * P.g.η = log (Real.exp (P.L * P.g.η)) := (log_exp _).symm
      _ ≤ _ := log_le_log exp_pos_3 h
  have height_bound_9 : 2 ≤ P.ℓ := P.ell_ge_two
  have pow_nonneg_2 : 0 ≤ P.ℓ ^ (2 * c + 4) := pow_nonneg (by linarith) _
  have h_intro_41 : P.ℓ ≤ P.ℓ ^ (2 * c + 4) := le_self_pow₀ (by linarith) (by omega)
  have hlm : 0 ≤ log (m : ℝ) := log_nonneg (by linarith)
  have h_coeff_bound_10 : P.ℓ ≤ |D| * log x :=
    h_bound_42.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) hlm).trans
      (mul_le_mul_of_nonneg_left (log_le_log hm0 h_deriv_on_ratfunc) (abs_nonneg D)))
  have hL : log x ^ (2 * c + 4) ≤ x ^ (1 / 2 - δ) := by
    have rank_subset_le : 0 ≤ log x := log_nonneg (by linarith)
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg rank_subset_le _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have house_pow_le_pow_house : P.ℓ ^ (2 * c + 4) ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 4) ≤ (|D| * log x) ^ (2 * c + 4) := pow_le_pow_left₀ (by linarith) h_coeff_bound_10 _
      _ = |D| ^ (2 * c + 4) * log x ^ (2 * c + 4) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hZT : log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ :=
    (log_le_log (by linarith) P.Z_O_i_le_S).trans P.log_T_bound
  have h_derivation_4 : 0 < √x := by linarith
  have fourier_parity : C * P.ℓ ^ (2 * c + 4) / m ≤ |C| * P.ℓ ^ (2 * c + 4) / √x :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) pow_nonneg_2) hm0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) pow_nonneg_2) h_derivation_4 P_holds_for_algebra_map)
  have implies_euclidean_plane : 24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      96 * P.ℓ ^ (2 * c + 4) / √x :=
    div_le_div_of_nonneg_right (by linarith) hs0
  have hE : C * P.ℓ ^ (2 * c + 4) / m +
      24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
    calc _ ≤ |C| * P.ℓ ^ (2 * c + 4) / √x + 96 * P.ℓ ^ (2 * c + 4) / √x := add_le_add fourier_parity implies_euclidean_plane
      _ = (|C| + 96) * P.ℓ ^ (2 * c + 4) / √x := by ring
      _ ≤ (|C| + 96) * (|D| ^ (2 * c + 4) * x ^ (1 / 2 - δ)) / √x := by
        gcongr
      _ = (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
        rw [sqrt_eq_rpow, mul_div_assoc, mul_div_assoc, ← rpow_sub hx0,
          show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
        ring
  linarith

end additive_combinatorics_sieve
