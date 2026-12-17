module

public import Proofs.prime_sum_integral
public import Proofs.analytic_zero_factorization
public import Proofs.log_derivative_root_bound
public import Proofs.auxiliary_function_bound
public import Proofs.log_derivative_disk_bound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace spectral_character_approximation

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace log_derivative_and_kernel_bounds

theorem log_deriv_product_polynomial_plus_g {n : ℕ} (ρ : Fin n → ℂ) (g : ℂ → ℂ) (z : ℂ)
    (hg : Differentiable ℂ g) (hz : (∏ i, (z - ρ i)) * g z ≠ 0) :
    logDeriv (fun w => (∏ i, (w - ρ i)) * g w) z = ∑ i, (z - ρ i)⁻¹ + logDeriv g z := by
  have hP : ∏ i, (z - ρ i) ≠ 0 := left_ne_zero_of_mul hz
  have h_cond : g z ≠ 0 := right_ne_zero_of_mul hz
  have hi : ∀ i, z - ρ i ≠ 0 := fun i => (Finset.prod_ne_zero_iff.mp hP) i (Finset.mem_univ i)
  have h_sum_elim_eq : (fun w => ∏ i, (w - ρ i)) = ∏ i ∈ Finset.univ, fun w => w - ρ i := by
    funext w; rw [Finset.prod_apply]
  show logDeriv ((fun w => ∏ i, (w - ρ i)) * g) z = _
  rw [logDeriv_mul z hP h_cond (by fun_prop) (hg z), h_sum_elim_eq,
    logDeriv_prod (fun i _ => hi i) (fun i _ => by fun_prop)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [logDeriv_apply]

theorem poisson_kernel_integral_bound (a γ t : ℝ) (ha : 0 < a) :
    ∫ u in t..t + 1, a / (a ^ 2 + (u - γ) ^ 2) ≤ Real.pi := by
  have hpos : ∀ u : ℝ, 0 < a ^ 2 + (u - γ) ^ 2 := fun u => by positivity
  have hderiv : ∀ u, HasDerivAt (fun u => Real.arctan ((u - γ) / a))
      (a / (a ^ 2 + (u - γ) ^ 2)) u := by
    intro u
    have h1 : HasDerivAt (fun u => (u - γ) / a) (1 / a) u :=
      ((hasDerivAt_id' u).sub_const γ).div_const a
    convert h1.arctan using 1
    field_simp
  have hcont : Continuous fun u : ℝ => a / (a ^ 2 + (u - γ) ^ 2) :=
    continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable _ _)]
  linarith [Real.arctan_lt_pi_div_two ((t + 1 - γ) / a),
    Real.neg_pi_div_two_lt_arctan ((t - γ) / a)]

theorem nonempty_for_prime (D : analytic_input_data sh) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (k : D.idx) (c : ℂ), c.re = 2 →
    ∃ (n : ℕ) (ρ : Fin n → ℂ), (n : ℝ) ≤ L * Real.log (2 + |c.im|) ∧ (∀ i, (ρ i).re ≤ 1 / 2) ∧
      ∀ z, ‖z - c‖ ≤ 13 / 8 → D.fn k z ≠ 0 →
        ‖logDeriv (D.fn k) z - ∑ i, (z - ρ i)⁻¹‖ ≤ L * Real.log (2 + |c.im|) := by
  obtain ⟨K, hK⟩ := log_derivative_disk_bounds.log_derivative_uniform_bound_exists
  set C := D.C with h_c_def_3
  set B := D.B with b_def
  set a := Real.log (C ^ 2 + 2) + |B| * Real.log 3 with ha_def
  set h_zero_smul := a / Real.log 2 + |B| with set_max_bound
  set h_level5_prop := 1 + Real.log 14 / Real.log (15 / 14) with log_ratio_def
  set L := (1 / Real.log (15 / 14) + |K| * h_level5_prop) * h_zero_smul with hessian_def
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_witness_37 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have log_fourteen_nonneg : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  have h_log_fifteen_fourteen_pos : 0 < Real.log (15 / 14) := Real.log_pos (by norm_num)
  have ha0 : 0 ≤ a := add_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg C]))
    (mul_nonneg (abs_nonneg B) h_witness_37)
  have eval_at_zero : 0 ≤ h_zero_smul := add_nonneg (div_nonneg ha0 linear_le_tower.le) (abs_nonneg B)
  have h_sum_nonneg_13 : 0 ≤ h_level5_prop := add_nonneg zero_le_one (div_nonneg log_fourteen_nonneg h_log_fifteen_fourteen_pos.le)
  have h_nonneg_27 : 0 ≤ L := mul_nonneg (add_nonneg (div_nonneg zero_le_one h_log_fifteen_fourteen_pos.le)
    (mul_nonneg (abs_nonneg K) h_sum_nonneg_13)) eval_at_zero
  refine ⟨L, h_nonneg_27, fun k c hc => ?_⟩
  set x := |c.im| with h_x_def
  have hx0 : 0 ≤ x := abs_nonneg _
  have hfc : D.fn k c ≠ 0 := D.fn_ne_zero k c (by rw [hc]; norm_num)
  have nu_sum_eq_m : c = 2 + (c.im : ℂ) * I := by apply Complex.ext <;> simp [hc]
  have ideal_restriction_norm_bound : 1 / C ≤ ‖D.fn k c‖ := by
    have h := D.lower k c.im
    rwa [← nu_sum_eq_m] at h
  have c_pos : 0 < C := by
    by_contra hC
    push_neg at hC
    have h := D.exists_critical_growth_constant k c (by rw [hc]; norm_num)
    have h1 : C * (1 + ‖c‖) ^ B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (by positivity)
    exact hfc (norm_le_zero_iff.mp (h.trans h1))
  set Y := (5 + x) ^ |B| with h_y_def_4
  have h_r_bound_le_qy : 1 ≤ Y := Real.one_le_rpow (by linarith) (abs_nonneg B)
  set M := C ^ 2 * Y + 2 with matrix_def_proof
  have hM2 : 2 ≤ M := by nlinarith [sq_nonneg C]
  have hM : ∀ z, ‖z - c‖ ≤ 15 / 8 → ‖D.fn k z‖ ≤ M * ‖D.fn k c‖ := by
    intro z hz
    have hasFDeriv_re_of_hasDerivAt : 0 ≤ z.re := by
      have h1 := (Complex.abs_re_le_norm (z - c)).trans hz
      rw [sub_re, hc] at h1
      linarith [(abs_le.mp h1).1]
    have derivation_valuation_transfer_from_hypotheses : ‖c‖ ≤ 2 + x := by
      have h := Complex.norm_le_abs_re_add_abs_im c
      rw [hc] at h
      norm_num at h
      linarith
    have h_z_eq_neg_sum : ‖z‖ ≤ 4 + x := by
      have h := norm_add_le (z - c) c
      rw [sub_add_cancel] at h
      linarith
    have hgr := D.exists_critical_growth_constant k z hasFDeriv_re_of_hasDerivAt
    have house_pow_le_pow_house : (1 + ‖z‖) ^ B ≤ Y := by
      calc (1 + ‖z‖) ^ B ≤ (1 + ‖z‖) ^ |B| :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (le_abs_self B)
        _ ≤ Y := Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg B)
    have h_cy_ne_zero : ‖D.fn k z‖ ≤ C * Y := hgr.trans (mul_le_mul_of_nonneg_left house_pow_le_pow_house c_pos.le)
    calc ‖D.fn k z‖ ≤ C * Y := h_cy_ne_zero
      _ = C ^ 2 * Y * (1 / C) := by field_simp
      _ ≤ C ^ 2 * Y * ‖D.fn k c‖ := mul_le_mul_of_nonneg_left ideal_restriction_norm_bound (by positivity)
      _ ≤ M * ‖D.fn k c‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have log_five_le_four : Real.log (5 + x) ≤ Real.log 3 + Real.log (2 + x) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h_log_two_nonneg : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
  have rank_subset_le : 0 ≤ Real.log (2 + x) := linear_le_tower.le.trans h_log_two_nonneg
  have h_log_nonneg_16 : Real.log M ≤ h_zero_smul * Real.log (2 + x) := by
    have place_log_norm_bound : M ≤ (C ^ 2 + 2) * Y := by nlinarith [sq_nonneg C]
    have chain_link := mul_le_mul_of_nonneg_left log_five_le_four (abs_nonneg B)
    have h_idempotent_9 : a ≤ a / Real.log 2 * Real.log (2 + x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ linear_le_tower]
      exact mul_le_mul_of_nonneg_left h_log_two_nonneg ha0
    calc Real.log M ≤ Real.log ((C ^ 2 + 2) * Y) := Real.log_le_log (by linarith) place_log_norm_bound
      _ = Real.log (C ^ 2 + 2) + |B| * Real.log (5 + x) := by
          rw [Real.log_mul (by positivity) (by positivity), h_y_def_4, Real.log_rpow (by linarith)]
      _ ≤ a + |B| * Real.log (2 + x) := by rw [ha_def]; linarith
      _ ≤ h_zero_smul * Real.log (2 + x) := by rw [set_max_bound, add_mul]; linarith
  have log_nonneg_3 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  obtain ⟨n, ρ, g, hρ, hg, hg0, hfg⟩ := log_derivative_disk_bounds.factor_out_zeros_in_ball (D.fn k) c (D.entire_function_subalgebra k) hfc
  have hn := log_derivative_disk_bounds.log_derivative_bound_at_root (D.fn k) g c n ρ M hg hρ hfg hfc hM
  have hq := log_derivative_disk_bounds.auxiliary_function_bound (D.fn k) g c n ρ M hg hρ hfg hfc hM
  set A := Real.log M + n * Real.log 14 with ha_def_2
  have h_poly_coeff_nonneg : 0 ≤ A := add_nonneg log_nonneg_3 (mul_nonneg (Nat.cast_nonneg n) log_fourteen_nonneg)
  have exp_nilpotent_intertiner : ∀ z, ‖z - c‖ ≤ 7 / 4 → ‖g z‖ ≤ Real.exp A * ‖g c‖ := by
    intro z hz
    calc ‖g z‖ ≤ M * 14 ^ n * ‖g c‖ := hq z hz
      _ = Real.exp A * ‖g c‖ := by
          rw [ha_def_2, Real.exp_add, Real.exp_log (by linarith), Real.exp_nat_mul,
            Real.exp_log (by norm_num)]
  have hBC := hK g c A hg hg0 h_poly_coeff_nonneg exp_nilpotent_intertiner
  have hn' : (n : ℝ) ≤ Real.log M / Real.log (15 / 14) := by
    rw [le_div_iff₀ h_log_fifteen_fourteen_pos]; exact hn
  have l_x_prime_eq : L * Real.log (2 + x) = h_zero_smul * Real.log (2 + x) / Real.log (15 / 14) +
      |K| * (h_level5_prop * (h_zero_smul * Real.log (2 + x))) := by
    rw [hessian_def]; ring
  have h_prod_bound : 0 ≤ |K| * (h_level5_prop * (h_zero_smul * Real.log (2 + x))) := by positivity
  have first_map_eq : 0 ≤ h_zero_smul * Real.log (2 + x) / Real.log (15 / 14) := by positivity
  have hA : A ≤ h_level5_prop * (h_zero_smul * Real.log (2 + x)) := by
    have h1 : (n : ℝ) * Real.log 14 ≤ Real.log M / Real.log (15 / 14) * Real.log 14 :=
      mul_le_mul_of_nonneg_right hn' log_fourteen_nonneg
    calc A = Real.log M + n * Real.log 14 := rfl
      _ ≤ Real.log M + Real.log M / Real.log (15 / 14) * Real.log 14 := by linarith
      _ = h_level5_prop * Real.log M := by rw [log_ratio_def]; ring
      _ ≤ h_level5_prop * (h_zero_smul * Real.log (2 + x)) := mul_le_mul_of_nonneg_left h_log_nonneg_16 h_sum_nonneg_13
  refine ⟨n, ρ, ?_, ?_, ?_⟩
  · have h1 : Real.log M / Real.log (15 / 14) ≤ h_zero_smul * Real.log (2 + x) / Real.log (15 / 14) := by
      gcongr
    linarith
  · intro i
    by_contra h
    push_neg at h
    exact D.fn_ne_zero k (ρ i) h (by
      rw [hfg]
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)) _)
  · intro z hz hfz
    have h_sum_elim_eq : D.fn k = fun w => (∏ i, (w - ρ i)) * g w := funext hfg
    have hz' : (∏ i, (z - ρ i)) * g z ≠ 0 := by rw [← hfg]; exact hfz
    rw [h_sum_elim_eq, log_deriv_product_polynomial_plus_g ρ g z hg hz', add_sub_cancel_left]
    calc ‖logDeriv g z‖ ≤ K * A := hBC z hz
      _ ≤ |K| * A := mul_le_mul_of_nonneg_right (le_abs_self K) h_poly_coeff_nonneg
      _ ≤ |K| * (h_level5_prop * (h_zero_smul * Real.log (2 + x))) := mul_le_mul_of_nonneg_left hA (abs_nonneg K)
      _ ≤ L * Real.log (2 + x) := by linarith

end log_derivative_and_kernel_bounds

theorem analytic_input_data.log_deriv_and_integral_log_bound (D : analytic_input_data sh) : ∃ C : ℝ,
    (∀ (k : D.idx) (δ t : ℝ), 0 < δ → δ ≤ 1 →
      ∫ s in t..t + 1, |D.action_2 k δ s| ≤ C * Real.log (2 + |t|)) ∧
    ∀ (k : D.idx) (δ : ℝ) (s : ℂ), 0 < δ → δ ≤ 1 → 1 / 2 + δ ≤ s.re → s.re ≤ 3 →
      ‖logDeriv (D.fn k) s‖ ≤ C * Real.log (2 + |s.im|) / δ := by
  obtain ⟨L, l_pos, hL⟩ := log_derivative_and_kernel_bounds.nonempty_for_prime D
  have hpi := Real.pi_pos
  refine ⟨2 * (Real.pi + 1) * L, ?_, ?_⟩
  · intro k δ t hδ hδ1
    set c : ℂ := 2 + ((t + 1 / 2 : ℝ) : ℂ) * I with h_c_def_4
    have h_result : c.re = 2 := by simp [c]
    have h_inverse_in_set : c.im = t + 1 / 2 := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c h_result
    rw [h_inverse_in_set] at hn hE
    set is_pow_of_succ := Real.log (2 + |t + 1 / 2|) with log_cubed_def
    have h_rank_nonneg : 0 ≤ is_pow_of_succ := Real.log_nonneg (by linarith [abs_nonneg (t + 1 / 2)])
    have log_cubed_neg : is_pow_of_succ ≤ 2 * Real.log (2 + |t|) := by
      have ht := abs_add_le t (1 / 2)
      have height_of_finite_family_nonneg := abs_nonneg t
      rw [log_cubed_def, ← Real.log_rpow (by linarith)]
      apply Real.log_le_log (by linarith [abs_nonneg (t + 1 / 2)])
      rw [show (2 + |t|) ^ (2 : ℝ) = (2 + |t|) ^ (2 : ℕ) by norm_cast]
      norm_num at ht ⊢
      nlinarith
    set P : Fin n → ℝ → ℝ := fun i u =>
      (1 / 2 + δ - (ρ i).re) / ((1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2) with h_p_def_3
    have hai : ∀ i, 0 < 1 / 2 + δ - (ρ i).re := fun i => by linarith [hρ i]
    have h_p_nonneg : ∀ i u, 0 ≤ P i u := fun i u => div_nonneg (hai i).le (by positivity)
    have hcont : ∀ i, Continuous (P i) := fun i => by
      have hpos : ∀ u : ℝ, 0 < (1 / 2 + δ - (ρ i).re) ^ 2 + (u - (ρ i).im) ^ 2 :=
        fun u => by have := hai i; positivity
      exact continuous_const.div (by fun_prop) (fun u => (hpos u).ne')
    have existence_special_eigenvector : ∀ u ∈ Set.Icc t (t + 1), |D.action_2 k δ u| ≤ ∑ i, P i u + L * is_pow_of_succ := by
      intro u hu
      set s : ℂ := 1 / 2 + δ + u * I with h_sigma_over_sqrt_m
      have hr : (s - c).re = δ - 3 / 2 := by simp [s, c]; ring
      have hi : (s - c).im = u - t - 1 / 2 := by simp [s, c]; ring
      have eval2_homogeneous_scaling_compatible_embedding_lifting : ‖s - c‖ ≤ 13 / 8 := by
        have hsq : ‖s - c‖ ^ 2 ≤ (13 / 8) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hr, hi]
          nlinarith [hu.1, hu.2]
        nlinarith [norm_nonneg (s - c)]
      have bilinear_form_sub_left : D.fn k s ≠ 0 := D.fn_ne_zero k s (by simp [s]; linarith)
      have h_k_exists_2 := hE s eval2_homogeneous_scaling_compatible_embedding_lifting bilinear_form_sub_left
      have hasFDeriv_re_of_hasDerivAt : ∀ i, ((s - ρ i)⁻¹).re = P i u := by
        intro i
        have h1 : (s - ρ i).re = 1 / 2 + δ - (ρ i).re := by simp [s]
        have h2 : (s - ρ i).im = u - (ρ i).im := by simp [s]
        rw [Complex.inv_re, Complex.normSq_apply, h1, h2, h_p_def_3]
        ring
      have hw : D.action_2 k δ u = (∑ i, (s - ρ i)⁻¹).re +
          (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re := by
        rw [analytic_input_data.action_2, ← Complex.add_re, add_sub_cancel]
      rw [hw, Complex.re_sum]
      simp only [hasFDeriv_re_of_hasDerivAt]
      calc |∑ i, P i u + (logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re|
          ≤ |∑ i, P i u| + |(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹).re| := abs_add_le _ _
        _ ≤ ∑ i, P i u + L * is_pow_of_succ := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => h_p_nonneg i u)]
          exact add_le_add le_rfl ((Complex.abs_re_le_norm _).trans h_k_exists_2)
    have summable_norm : IntervalIntegrable (fun u => ∑ i, P i u) volume t (t + 1) :=
      (continuous_finset_sum _ fun i _ => hcont i).intervalIntegrable _ _
    have h_d_f_p : ∀ i, ∫ u in t..t + 1, P i u ≤ Real.pi := fun i =>
      log_derivative_and_kernel_bounds.poisson_kernel_integral_bound _ _ t (hai i)
    calc ∫ s in t..t + 1, |D.action_2 k δ s| ≤ ‖∫ s in t..t + 1, |D.action_2 k δ s|‖ :=
          Real.le_norm_self _
      _ ≤ ∫ u in t..t + 1, (∑ i, P i u + L * is_pow_of_succ) := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          · exact Filter.Eventually.of_forall fun u hu => by
              rw [Real.norm_eq_abs, abs_abs]; exact existence_special_eigenvector u ⟨hu.1.le, hu.2⟩
          · exact summable_norm.add intervalIntegrable_const
      _ = (∑ i, ∫ u in t..t + 1, P i u) + L * is_pow_of_succ := by
          rw [intervalIntegral.integral_add summable_norm intervalIntegrable_const,
            intervalIntegral.integral_finset_sum fun i _ => (hcont i).intervalIntegrable _ _,
            intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
      _ ≤ (∑ _i : Fin n, Real.pi) + L * is_pow_of_succ := by
          gcongr with i
          exact h_d_f_p i
      _ = n * Real.pi + L * is_pow_of_succ := by simp
      _ ≤ (Real.pi + 1) * (L * is_pow_of_succ) := by nlinarith
      _ ≤ (Real.pi + 1) * (L * (2 * Real.log (2 + |t|))) := by gcongr
      _ = 2 * (Real.pi + 1) * L * Real.log (2 + |t|) := by ring
  · intro k δ s hδ hδ1 hs1 pfaffian_as_determinant_of_submatrix
    set c : ℂ := 2 + (s.im : ℂ) * I with h_c_def_4
    have h_result : c.re = 2 := by simp [c]
    have h_inverse_in_set : c.im = s.im := by simp [c]
    obtain ⟨n, ρ, hn, hρ, hE⟩ := hL k c h_result
    rw [h_inverse_in_set] at hn hE
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ‖s - c‖ ≤ 13 / 8 := by
      have h := Complex.norm_le_abs_re_add_abs_im (s - c)
      have hr : (s - c).re = s.re - 2 := by simp [c]
      have hi : (s - c).im = 0 := by simp [c]
      rw [hr, hi, abs_zero, add_zero] at h
      have : |s.re - 2| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have bilinear_form_sub_left : D.fn k s ≠ 0 := D.fn_ne_zero k s (by linarith)
    have h_k_exists_2 := hE s eval2_homogeneous_scaling_compatible_embedding_lifting bilinear_form_sub_left
    have hsum : ‖∑ i, (s - ρ i)⁻¹‖ ≤ n / δ := by
      calc ‖∑ i, (s - ρ i)⁻¹‖ ≤ ∑ i, ‖(s - ρ i)⁻¹‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin n, 1 / δ := Finset.sum_le_sum fun i _ => by
            rw [norm_inv, one_div]
            apply inv_anti₀ hδ
            calc δ ≤ (s - ρ i).re := by rw [sub_re]; linarith [hρ i]
              _ ≤ ‖s - ρ i‖ := Complex.re_le_norm _
        _ = n / δ := by simp [div_eq_mul_inv]
    set is_pow_of_succ := Real.log (2 + |s.im|) with log_cubed_def
    have hlg : 0 ≤ is_pow_of_succ := Real.log_nonneg (by linarith [abs_nonneg s.im])
    have log_cubed_nonneg_2 : 0 ≤ L * is_pow_of_succ := mul_nonneg l_pos hlg
    calc ‖logDeriv (D.fn k) s‖
        = ‖(logDeriv (D.fn k) s - ∑ i, (s - ρ i)⁻¹) + ∑ i, (s - ρ i)⁻¹‖ := by
          rw [sub_add_cancel]
      _ ≤ L * is_pow_of_succ + n / δ := (norm_add_le _ _).trans (add_le_add h_k_exists_2 hsum)
      _ ≤ L * is_pow_of_succ / δ + L * is_pow_of_succ / δ := by
          gcongr
          exact le_div_self log_cubed_nonneg_2 hδ hδ1
      _ = 2 * (L * is_pow_of_succ) / δ := by ring
      _ ≤ 2 * (Real.pi + 1) * L * is_pow_of_succ / δ := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hpi.le log_cubed_nonneg_2])
            (inv_nonneg.mpr hδ.le)

end spectral_character_approximation
