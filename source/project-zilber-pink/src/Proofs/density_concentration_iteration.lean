module
public import Proofs.siegel_lemma_sieve
public import Proofs.decay_rate_existence
public import Proofs.weighted_analytic_order_sum_2
public import Proofs.truncation_defect_lipschitz

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.density_concentration_iteration
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem density_upper_bound_density_concentration_iteration {t lam : ℝ} (hl : 0 < lam) (μ : ℝ) : adjusted_difference t lam μ ≤ 1 := by
  unfold adjusted_difference capped_ratio uncapped_ratio
  have h1 := min_le_left (1 : ℝ) (max μ 0 / t)
  have h2 : 0 ≤ max μ 0 / lam := div_nonneg (le_max_right _ _) hl.le
  linarith

theorem density_measurable (t lam : ℝ) : Measurable (adjusted_difference t lam) := by
  unfold adjusted_difference capped_ratio uncapped_ratio
  fun_prop

theorem summable_recursive_vanishing {γ : ℝ → ℝ} (h_card_sum_2 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (r : ℕ)
    {m : ℕ} (hm : B ≤ m) : decreasing_truncated_sequence_prop m (fold_list γ (1 / (2 * (B : ℝ))) r) := by
  refine ⟨fun i => ?_, ⟨((r : ℝ) / 4).toNNReal, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · exact (iterate_step_gap_bounds.measurable_in_gamma h_card_sum_2 _ r i).real_toNNReal
  · exact Real.toNNReal_le_toNNReal (iterate_step_gap_bounds.upper_bound_N4 (hγ μ) (by positivity) r i)
  · exact Real.toNNReal_le_toNNReal (iterate_step_gap_bounds.antitone_in_i (by positivity) r (Nat.le_succ i))
  · funext μ
    show (iterate_step_gap_bounds.fold_list (γ μ) _ r i).toNNReal = 0
    rw [iterate_step_gap_bounds.vanishes_explicit (hγ μ) hB r (hm.trans hi)]
    simp

theorem quarter_r_bound {γ : ℝ → ℝ} (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (fold_list γ e r i μ : ℝ) ≤ r / 4 := by
  show ((iterate_step_gap_bounds.fold_list (γ μ) e r i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal _ (iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds _ _ _ _)]
  exact iterate_step_gap_bounds.upper_bound_N4 (hγ μ) he r i

theorem incremental_bound (γ : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) (μ : ℝ) :
    (fold_list γ e r i μ : ℝ) ≤ fold_list γ e r (i + 1) μ + max (γ μ) 0 := by
  show ((iterate_step_gap_bounds.fold_list (γ μ) e r i).toNNReal : ℝ) ≤ ((iterate_step_gap_bounds.fold_list (γ μ) e r (i + 1)).toNNReal : ℝ) + _
  rw [Real.coe_toNNReal _ (iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds _ _ _ _), Real.coe_toNNReal _ (iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds _ _ _ _)]
  exact iterate_step_gap_bounds.step_bound_iterate_step_gap_bounds he r i

theorem log_lipschitz {t lam : ℝ} (ht : 0 < t) (main_result_with_hypotheses_padic_matrix_lie_algebra : t ≤ lam) {e : ℝ} (he : 0 ≤ e) (r i : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') :
    |(fold_list (adjusted_difference t lam) e r i μ : ℝ) - fold_list (adjusted_difference t lam) e r i μ'| ≤ r / 2 * |Real.log μ - Real.log μ'| := by
  have hc : ∀ x, (fold_list (adjusted_difference t lam) e r i x : ℝ) = iterate_step_gap_bounds.fold_list (adjusted_difference t lam x) e r i := fun x =>
    Real.coe_toNNReal _ (iterate_step_gap_bounds.nonneg_iterate_step_gap_bounds _ _ _ _)
  rw [hc, hc]
  have h1 := iterate_step_gap_bounds.gamma_lipschitz (γ := adjusted_difference t lam μ) (γ' := adjusted_difference t lam μ') he r i
  have hg : ∀ x, 0 < x → adjusted_difference t lam x = zmod_equidistribution_main.power_param t lam x := by
    intro x hx
    unfold adjusted_difference capped_ratio uncapped_ratio zmod_equidistribution_main.power_param
    rw [max_eq_left hx.le]
    ring
  have h2 := zmod_equidistribution_main.max_lipschitz_log ht main_result_with_hypotheses_padic_matrix_lie_algebra hμ hμ'
  rw [← hg μ hμ, ← hg μ' hμ'] at h2
  calc _ ≤ (r : ℝ) / 4 * |max (adjusted_difference t lam μ) 0 - max (adjusted_difference t lam μ') 0| := h1
    _ ≤ (r : ℝ) / 4 * (2 * |Real.log μ - Real.log μ'|) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

theorem equals_density {k : ℕ} {lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    fold_list (decay_rate_function k lam) e N = fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k))) e N := by
  funext i μ
  show (iterate_step_gap_bounds.fold_list (decay_rate_function k lam μ) e N i).toNNReal =
    (iterate_step_gap_bounds.fold_list (adjusted_difference (lam / k) ((k : ℝ) * (lam / k)) μ) e N i).toNNReal
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases le_or_gt 0 μ with hμ | hμ
  · have : decay_rate_function k lam μ = adjusted_difference (lam / k) ((k : ℝ) * (lam / k)) μ := by
      unfold decay_rate_function adjusted_difference capped_ratio uncapped_ratio
      rw [max_eq_left hμ, mul_div_cancel₀ lam hk'.ne', div_div_eq_mul_div]
      ring
    rw [this]
  · have h1 : decay_rate_function k lam μ ≤ 0 := by
      unfold decay_rate_function
      have hx : μ * k / lam ≤ μ / lam := div_le_div_of_nonneg_right (by nlinarith) hl.le
      have hm := min_le_right (1 : ℝ) (μ * k / lam)
      have e2_intertwining : 2 * μ / lam = 2 * (μ / lam) := by ring
      rw [e2_intertwining]
      linarith
    have h2 : adjusted_difference (lam / k) ((k : ℝ) * (lam / k)) μ ≤ 0 := by
      unfold adjusted_difference capped_ratio uncapped_ratio
      rw [max_eq_right hμ.le]
      simp
    rw [iterate_step_gap_bounds.zero_gamma h1 he, iterate_step_gap_bounds.zero_gamma h2 he]

theorem zero_base_density_concentration_iteration (γ : ℝ → ℝ) (e : ℝ) : fold_list γ e 0 = 0 := by
  funext i μ
  show (iterate_step_gap_bounds.fold_list (γ μ) e 0 i).toNNReal = 0
  simp [iterate_step_gap_bounds.fold_list]

theorem is_loc_density_concentration_iteration_2 (H N' : ℕ) : Loc (weighted_index_function_def H N') := by
  refine ⟨{trace_JAJA H 0, trace_JAJA N' 1}, fun x y hxy => ?_⟩
  have h0 : x (trace_JAJA H 0) = y (trace_JAJA H 0) := hxy _ (by simp)
  have h1 : x (trace_JAJA N' 1) = y (trace_JAJA N' 1) := hxy _ (by simp)
  simp only [weighted_index_function_def, inv_apply_2, submodule_finite_support_basis]
  rw [h0, h1]

theorem is_loc_density_concentration_iteration_3 (N' : ℕ) : Loc (difference_index_function_def N') := by
  refine ⟨{trace_JAJA N' 2, trace_JAJA N' 1}, fun x y hxy => ?_⟩
  have h0 : x (trace_JAJA N' 2) = y (trace_JAJA N' 2) := hxy _ (by simp)
  have h1 : x (trace_JAJA N' 1) = y (trace_JAJA N' 1) := hxy _ (by simp)
  simp only [difference_index_function_def, inv_apply_2, submodule_finite_support_basis]
  rw [h0, h1]

theorem log_bound_by_G_seventh {S G L z lam Y Q N : ℝ} (hN : 1 ≤ N) (hS : 100 ≤ S) (hG : 1 ≤ G) (hL2 : 2 ≤ L)
    (h_finrank_le_s : Real.log S ≤ L) (gamma_reduced_eq : Real.log G ≤ L) (subfield_gen_canonical_le : Real.log Y ≤ L) (hY : 1 ≤ Y) (coordinate_satisfies_H : 1 ≤ z)
    (h_witness_4 : z ≤ Real.sqrt S) (hQ : 1 ≤ Q) (hQz : Real.log Q ≤ 7 * z) (is_homogeneous_2 : S ^ 40 ≤ lam) :
    N * ((S ^ 30 + 240 * lam * (40 * Real.sqrt (2 * Real.log Q + 2) *
        (1 + Real.log (Real.sqrt (2 * Real.log Q + 2) * G ^ 2)) + 4) ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) +
      S ^ 30 + 2 * S ^ 30 ≤ 4 * 10 ^ 8 * N * lam * z * L ^ 3 := by
  set σ := Real.sqrt (2 * Real.log Q + 2) with hσ
  have h_l_bound : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hσ2 : σ ^ 2 = 2 * Real.log Q + 2 := Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by
    rw [hσ, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_sigma_exists_2 : 0 < σ := by linarith
  have h_sigma_cond : σ ^ 2 ≤ 16 * z := by rw [hσ2]; linarith
  have hS0 : 0 < S := by linarith
  have norm_nonneg_z : 0 < z := by linarith
  have h_cont_diff_log_norm : Real.log z ≤ L / 2 := by
    have h1 : Real.log z ≤ Real.log (Real.sqrt S) := Real.log_le_log norm_nonneg_z h_witness_4
    rw [Real.log_sqrt hS0.le] at h1
    linarith
  have h_log_bound_34 : Real.log σ ≤ 2 * L := by
    have h1 : Real.log σ = Real.log (σ ^ 2) / 2 := by rw [Real.log_pow]; push_cast; ring
    have h2 : Real.log (σ ^ 2) ≤ Real.log (16 * z) := Real.log_le_log (by positivity) h_sigma_cond
    have h3 : Real.log (16 * z) = Real.log 16 + Real.log z := Real.log_mul (by norm_num) norm_nonneg_z.ne'
    have h4 : Real.log 16 < 3 := by
      have : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
      rw [this]; linarith [Real.log_two_lt_d9]
    rw [h1]; linarith
  have h_log_sigma_nonneg : 0 ≤ Real.log σ := Real.log_nonneg hσ1
  have log_g_nonneg_2 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hA : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_sigma_exists_2.ne' (by positivity), Real.log_pow]; push_cast; ring
  set A := 1 + Real.log (σ * G ^ 2) with ha_def_2
  have h_poly_coeff_nonneg : 0 ≤ A := by rw [ha_def_2, hA]; linarith
  have ideal_to_etale : A ≤ 5 * L := by rw [ha_def_2, hA]; linarith
  set ρ := 40 * σ * A + 4 with hρ
  have h_delta_bound_3 : 0 ≤ ρ := by positivity
  have h_sigma_f_alg_map : 2 ≤ σ * L := by
    have := mul_le_mul hσ1 hL2 (by norm_num) h_sigma_exists_2.le
    linarith
  have h_theta_bound : ρ ≤ 202 * σ * L := by
    have : σ * A ≤ σ * (5 * L) := mul_le_mul_of_nonneg_left ideal_to_etale h_sigma_exists_2.le
    rw [hρ]; linarith
  have h_pow_bound_5 : ρ ^ 2 ≤ 652864 * z * L ^ 2 := by
    have h1 : ρ ^ 2 ≤ (202 * σ * L) ^ 2 := pow_le_pow_left₀ h_delta_bound_3 h_theta_bound 2
    have h2 : (202 * σ * L) ^ 2 = 40804 * σ ^ 2 * L ^ 2 := by ring
    have h3 : 40804 * σ ^ 2 * L ^ 2 ≤ 40804 * (16 * z) * L ^ 2 := by
      have := sq_nonneg L
      gcongr
    linarith
  have h_valid_pair : Real.log (2 * (2 * Y)) ≤ 2 * L := by
    rw [show (2 : ℝ) * (2 * Y) = 4 * Y by ring, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 4 < 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    linarith
  have h_log_nonneg_2 : 0 ≤ Real.log (2 * (2 * Y)) := Real.log_nonneg (by linarith)
  have h_lam_nonneg : 0 ≤ lam := le_trans (by positivity) is_homogeneous_2
  have hT : 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ 313374720 * (lam * z * L ^ 3) := by
    have h1 : lam * ρ ^ 2 ≤ lam * (652864 * z * L ^ 2) := mul_le_mul_of_nonneg_left h_pow_bound_5 h_lam_nonneg
    have h2 : lam * ρ ^ 2 * Real.log (2 * (2 * Y)) ≤ lam * (652864 * z * L ^ 2) * (2 * L) :=
      mul_le_mul h1 h_valid_pair h_log_nonneg_2 (by positivity)
    have h3 : lam * (652864 * z * L ^ 2) * (2 * L) = 1305728 * (lam * z * L ^ 3) := by ring
    linarith
  have valuation_bound_submodule_2 : 0 ≤ N := by linarith
  have h_self_pow : S ^ 30 ≤ lam := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) is_homogeneous_2
  have pade_approx_main : 8 ≤ L ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL2 3
    norm_num at this; linarith
  have z_not_in_lattice : 8 ≤ z * L ^ 3 := by
    have := mul_le_mul coordinate_satisfies_H pade_approx_main (by norm_num) norm_nonneg_z.le
    linarith
  have z_sub_x_ne_zero : 8 * lam ≤ lam * z * L ^ 3 := by
    have := mul_le_mul_of_nonneg_left z_not_in_lattice h_lam_nonneg
    linarith
  have h_meet_step := mul_le_mul_of_nonneg_left hT valuation_bound_submodule_2
  have h_contradiction := mul_le_mul_of_nonneg_left h_self_pow valuation_bound_submodule_2
  have n_def_eq := mul_le_mul_of_nonneg_left z_sub_x_ne_zero valuation_bound_submodule_2
  have det_diophantine : S ^ 30 ≤ N * S ^ 30 := le_mul_of_one_le_left (by positivity) hN
  have hE : N * ((S ^ 30 + 240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + S ^ 30) + S ^ 30 + 2 * S ^ 30 =
      2 * (N * S ^ 30) + N * (240 * lam * ρ ^ 2 * Real.log (2 * (2 * Y))) + 3 * S ^ 30 := by ring
  have hR : 4 * 10 ^ 8 * N * lam * z * L ^ 3 = 400000000 * (N * (lam * z * L ^ 3)) := by ring
  have valuation_compat : N * (313374720 * (lam * z * L ^ 3)) = 313374720 * (N * (lam * z * L ^ 3)) := by ring
  have valuation_compat_expansion : N * (8 * lam) = 8 * (N * lam) := by ring
  rw [hE, hR]
  rw [valuation_compat] at h_meet_step
  rw [valuation_compat_expansion] at n_def_eq
  have hX : 0 ≤ N * (lam * z * L ^ 3) := by positivity
  linarith

theorem scaled_count_log_upper_bound {S z : ℝ} {Y q n : ℕ} (hS : 1 ≤ S) (hY : 1 ≤ Y) (hq : 1 ≤ q) (hn : 6 ≤ n)
    (hnz : (n : ℝ) ≤ z) (h_sep : n * Real.log Y ≤ z) (hqz : Real.log q ≤ z) (h_intro_97 : 20 * Real.log S ≤ z) :
    Real.log ((Y * (max q ((2 * Y) ^ (n + 6)) * ⌈S ^ 20⌉₊) : ℕ) : ℝ) ≤ 7 * z := by
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h_bound_99 : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have s_pow_20_pos : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hc1 : (1 : ℝ) ≤ ((⌈S ^ 20⌉₊ : ℕ) : ℝ) := s_pow_20_pos.trans (Nat.le_ceil _)
  have hM1 : (1 : ℝ) ≤ ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) := by
    exact_mod_cast hq.trans (le_max_left _ _)
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h_log_pos_3 : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg h_r_bound_le_qy
  have hA : Real.log (Y : ℝ) ≤ z := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith) h_log_pos_3
    linarith
  have hB : Real.log ((max q ((2 * Y) ^ (n + 6)) : ℕ) : ℝ) ≤ 4 * z := by
    rcases le_total q ((2 * Y) ^ (n + 6)) with h | h
    · rw [max_eq_right h]
      push_cast
      rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)]
      have h1 : ((n + 6 : ℕ) : ℝ) ≤ 2 * n := by push_cast; linarith
      have h2 : 0 ≤ Real.log 2 + Real.log (Y : ℝ) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h2
      have h4 := mul_le_mul_of_nonneg_left h_log_two_nonneg (show (0 : ℝ) ≤ 2 * n by linarith)
      nlinarith
    · rw [max_eq_left h]
      linarith
  have hC : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * z := by
    have h1 : ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ 2 * S ^ 20 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 20 by positivity)
      linarith
    have h2 : Real.log ((⌈S ^ 20⌉₊ : ℕ) : ℝ) ≤ Real.log (2 * S ^ 20) :=
      Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    push_cast at h2
    linarith
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  push_cast at hB
  linarith

end additive_combinatorics_sieve.density_concentration_iteration
