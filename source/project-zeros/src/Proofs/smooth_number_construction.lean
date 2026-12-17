module

public import Proofs.admissibility_rescaling
public import Proofs.admissible_witness_existence
public import Proofs.sieve_constant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.smooth_number_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem weight_preservation_under_threshold {c j : ℕ} {sc : sieve_parameter_context} {g : Parameters} {T'' : ℝ} (hW : integral_section_main c sc g sc.T) (h_indep_family_2 : sc.T ≤ T'')
    (house_pow_le_pow_house : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) : integral_section_main j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := hW
  have valuation_subring_integral : 0 < T'' := by linarith [sc.sc_T_lower_bound]
  refine ⟨h1.trans h_indep_family_2, h2.trans h_indep_family_2, house_pow_le_pow_house.trans h3, hb.trans h4, hb.trans h5, reduction_coordinate_height_dichotomy, fun P hP => ?_, z_sub_x_ne_zero⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) house_pow_le_pow_house
  gcongr

theorem existence_large_smooth_number (sc : sieve_parameter_context) {β : ℝ} (hβ : 1 ≤ β) {C k cH : ℕ}
    (hC : 10 * (cH + 1) * (2 * k + 3) + 30 * k + 40 ≤ C) (hY : (β * sc.T) ^ C ≤ sc.Y) (q : ℕ) [NeZero q]
    (h_log_inverse_eq : Real.log q ≤ sc.T / 4) :
    ∃ (Q₀ : ℕ) (_ : NeZero Q₀), (q : ℝ) * (4 * sc.T) ^ (k + 10) ≤ Q₀ ∧
      sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ Q₀ ∧ Real.log Q₀ ≤ 2 * sc.T := by
  have hT := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have h_pow_lt_one := sieve_parameter_context.sieve_context_lower_bounds sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have h_log_y_eq : Real.log sc.Y ≤ sc.T := by nlinarith [sc.log_bound_34, h_pow_lt_one.2.1]
  have log_beta_bound : 0 ≤ Real.log β := Real.log_nonneg hβ
  have log4_le_log_sc_t : Real.log 4 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_log_decay_bound : Real.log (β * sc.T) = Real.log β + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have is_homogeneous : (C : ℝ) * Real.log (β * sc.T) ≤ sc.T := by
    have hpos : 0 < (β * sc.T) ^ C := pow_pos (by nlinarith) C
    have h1 : Real.log ((β * sc.T) ^ C) ≤ Real.log sc.Y := Real.log_le_log hpos hY
    rw [Real.log_pow] at h1
    linarith
  have h_lam_nonneg : 0 ≤ Real.log (β * sc.T) := by rw [h_log_decay_bound]; linarith
  have height_log_bound : Real.log (4 * sc.T) ≤ 2 * Real.log (β * sc.T) := by
    rw [Real.log_mul (by norm_num) (by positivity), h_log_decay_bound]; linarith
  have h_log_bound_114 : Real.log (β * (4 * sc.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (β * sc.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have : Real.log β ≤ Real.log (β * sc.T) := by rw [h_log_decay_bound]; linarith
    nlinarith
  have spectrum_map_comp : 4 * ((k : ℝ) + 10) * Real.log (β * sc.T) ≤ C * Real.log (β * sc.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 * (k + 10) ≤ C by omega)) h_lam_nonneg
  have implication_chain : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (β * sc.T) ≤ C * Real.log (β * sc.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * cH * (2 * k + 3) ≤ C by nlinarith)) h_lam_nonneg
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have log_height_nonneg : 0 < sc.Y := by linarith [h_pow_lt_one.1]
  have good_point_ge_one : 1 ≤ (q : ℝ) * (4 * sc.T) ^ (k + 10) :=
    one_le_mul_of_one_le_of_one_le integral_valued_implies_bounded_denominator (one_le_pow₀ (by linarith))
  have log_bound_37 : Real.log ((q : ℝ) * (4 * sc.T) ^ (k + 10)) ≤ 3 * sc.T / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have e1 : ((k + 10 : ℕ) : ℝ) = (k : ℝ) + 10 := by push_cast; ring
    rw [e1]
    have h1 : ((k : ℝ) + 10) * Real.log (4 * sc.T) ≤ ((k : ℝ) + 10) * (2 * Real.log (β * sc.T)) :=
      mul_le_mul_of_nonneg_left height_log_bound (by positivity)
    linarith
  have h_log_m2_bound : Real.log (sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH) ≤ 3 * sc.T / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (β * (4 * sc.T) ^ (k + 1)) ≤
        (cH : ℝ) * ((2 * k + 3) * Real.log (β * sc.T)) :=
      mul_le_mul_of_nonneg_left h_log_bound_114 (Nat.cast_nonneg _)
    have h3 := sc.log_bound_34
    linarith
  obtain ⟨M, hM1, hM2, m_ge_one_2, h_log_nonneg_16⟩ : ∃ M : ℝ, (q : ℝ) * (4 * sc.T) ^ (k + 10) ≤ M ∧
      sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ M ∧ 1 ≤ M ∧ Real.log M ≤ 3 * sc.T / 2 := by
    rcases le_total ((q : ℝ) * (4 * sc.T) ^ (k + 10)) (sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH) with h | h
    · exact ⟨_, h, le_rfl, good_point_ge_one.trans h, h_log_m2_bound⟩
    · exact ⟨_, le_rfl, h, good_point_ge_one, log_bound_37⟩
  have q0_pos : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  have le_ceil_nat : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have ceil_le_two_mul_2 : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  refine ⟨⌈M⌉₊, ⟨q0_pos.ne'⟩, hM1.trans le_ceil_nat, hM2.trans le_ceil_nat, ?_⟩
  have h1 := Real.log_le_log (by positivity) ceil_le_two_mul_2
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have := Real.log_two_lt_d9
  linarith

set_option maxHeartbeats 800000 in
theorem existence_of_refined_parameters (hS : uniform_nonempty_property) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      diophantine_approximation_triple c sc g q₀ l L m a q →
      ∃ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
        diophantine_approximation_triple k (rescaled_structure sc k hG he) g q₀ l L m a q ∧ (4 * sc.T) ^ 10 ≤ sc.G ∧
        ∃ (Q₀ : ℕ) (_ : NeZero Q₀), (q : ℝ) * (rescaled_structure sc k hG he).T ^ 10 ≤ Q₀ ∧
          (q : ℝ) * (rescaled_structure sc k hG he).T ^ k ≤ Q₀ ∧
          Real.log Q₀ ≤ (rescaled_structure sc k hG he).T / 2 ∧ Nonempty (w.field_sieve_data (rescaled_structure sc k hG he) Q₀ a) := by
  obtain ⟨cH, hH⟩ := existence_of_bound_c_for hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 10 * (cH + 1) * (2 * k + 3) + 30 * k + 40 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro w sc g q₀ l L m a q _ h_set_eq_singleton
  obtain ⟨⟨⟨he, term_dkpmwk⟩, hW⟩, hG, hq₀, mem_iunion_witness, h_lift_mem_span, hL, hm, hst, hle, hon, h_ball_bound_2, hq, h_log_inverse_eq⟩ := h_set_eq_singleton
  have hT := sc.sc_T_lower_bound
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have pow_le_pow_scaled : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have a_pow_n_minus_one_bound : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have h_continuous_3 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ analytic_approx hj
  have h_decay_bound_10 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ beta_in_t hj
  have bound_le_t : ∀ i j : ℕ, (g.β * (4 * sc.T) ^ j) ^ i ≤ (g.β * sc.T) ^ ((2 * j + 1) * i) := by
    intro i j
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ j ≤ g.β * sc.T ^ (2 * j) := mul_le_mul_of_nonneg_left (a_pow_n_minus_one_bound j) (by linarith)
      _ ≤ g.β ^ (2 * j + 1) * sc.T ^ (2 * j + 1) :=
          mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ analytic_approx (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ (2 * j + 1) := (mul_pow _ _ _).symm
  have h_quadratic_form_lattice_bounds : 8 * sc.T ≤ sc.G := by
    have h1 := h_decay_bound_10 2 (by omega)
    have h2 : sc.T ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) pow_le_pow_scaled 2
    nlinarith
  have h_g_le_iterate : (4 * sc.T) ^ 10 ≤ sc.G :=
    ((a_pow_n_minus_one_bound 10).trans (h_continuous_3 _ (by omega))).trans ((pow_le_pow_left₀ (by linarith) pow_le_pow_scaled C).trans hG)
  have power_bound_7 : 4 * (4 * sc.T) ^ (k + 1) ≤ sc.T ^ C := by
    calc 4 * (4 * sc.T) ^ (k + 1) ≤ sc.T * sc.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (a_pow_n_minus_one_bound _) (by positivity) (by linarith)
      _ = sc.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ _ := h_continuous_3 _ (by omega)
  have h_component_weight_3 : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹ := by
    have hpos : 0 < (4 * sc.T) ^ (k + 1) := by positivity
    have h_diag_im_lower_bound : 0 < sc.T ^ C := by positivity
    calc 4 * sc.e ≤ 4 * (sc.T ^ C)⁻¹ := by linarith
      _ ≤ ((4 * sc.T) ^ (k + 1))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ h_diag_im_lower_bound, inv_mul_eq_div, le_div_iff₀ hpos]
        exact power_bound_7
  have hb1 : (g.β * (4 * sc.T)) ^ k ≤ (g.β * sc.T) ^ (3 * k) := by
    have := bound_le_t k 1
    rw [pow_one] at this
    simpa [show (2 * 1 + 1) * k = 3 * k by ring] using this
  refine ⟨h_quadratic_form_lattice_bounds, h_component_weight_3, ⟨⟨⟨?_, term_dkpmwk⟩, ?_⟩, ?_, hq₀, ?_, h_lift_mem_span, ?_, hm, hst, hle, hon, h_ball_bound_2, ?_, ?_⟩, h_g_le_iterate, ?_⟩
  · show ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ k)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  · show integral_section_main k sc g (4 * sc.T)
    exact weight_preservation_under_threshold hW (by linarith) ((a_pow_n_minus_one_bound k).trans (h_continuous_3 _ (by omega))) (hb1.trans (h_decay_bound_10 _ (by omega)))
  · show (g.β * (4 * sc.T)) ^ k ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
    refine le_max_of_le_right (tenth_root_bound_smooth_number_approximation (by positivity) ?_)
    calc ((g.β * (4 * sc.T)) ^ k) ^ 10 ≤ ((g.β * sc.T) ^ (3 * k)) ^ 10 := pow_le_pow_left₀ (by positivity) hb1 10
      _ = (g.β * sc.T) ^ (30 * k) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ C := h_decay_bound_10 _ (by omega)
      _ ≤ sc.G := hG
  · show (q₀ : ℝ) ≤ 4 * sc.T
    linarith
  · show Real.exp (L * g.η) ≤ q₀ * (1 - 1 / (4 * sc.T))
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / (4 * sc.T) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  · show (q₀ : ℝ) ^ m * (4 * sc.T) ^ k ≤ q
    exact (mul_le_mul_of_nonneg_left ((a_pow_n_minus_one_bound k).trans (h_continuous_3 _ (by omega))) (by positivity)).trans hq
  · show Real.log q ≤ 4 * sc.T / 4
    linarith
  · obtain ⟨Q₀, _, hQa, hQb, h_log_bound_158⟩ := existence_large_smooth_number sc hβ (C := C) (k := k) (cH := cH) (by omega)
      (hW.2.2.2.1.trans sc.lo_bounded_by_Y) q h_log_inverse_eq
    have hA1 : 1 ≤ 4 * sc.T := by linarith
    refine ⟨Q₀, inferInstance, ?_, ?_, ?_, ?_⟩
    · show (q : ℝ) * (4 * sc.T) ^ 10 ≤ Q₀
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQa
    · show (q : ℝ) * (4 * sc.T) ^ k ≤ Q₀
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQa
    · show Real.log Q₀ ≤ 4 * sc.T / 2
      linarith
    · have valuation_bound_9 : 4 * sc.T ≤ (4 * sc.T) ^ (k + 1) := le_self_pow₀ hA1 (by omega)
      have house_pow_le_pow_house : ((4 * sc.T) ^ (k + 1)) ^ cH ≤ sc.T ^ C := by
        rw [← pow_mul]; exact (a_pow_n_minus_one_bound _).trans (h_continuous_3 _ (by nlinarith))
      have hb : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ (g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH) := bound_le_t cH (k + 1)
      have h_base_param_eq : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ (g.β * sc.T) ^ C := hb.trans (h_decay_bound_10 _ (by nlinarith))
      have hbG : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := by
        refine le_max_of_le_right (tenth_root_bound_smooth_number_approximation (by positivity) ?_)
        calc ((g.β * (4 * sc.T) ^ (k + 1)) ^ cH) ^ 10 ≤ ((g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH)) ^ 10 :=
              pow_le_pow_left₀ (by positivity) hb 10
          _ = (g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH * 10) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ C := h_decay_bound_10 _ (by nlinarith)
          _ ≤ sc.G := hG
      have he1 : sc.e ≤ 1 := sc.linear_log_cubic_bound.trans (by rw [div_le_one (by linarith)]; linarith)
      have hτ : sc.τ ≤ (((4 * sc.T) ^ (k + 1)) ^ cH)⁻¹ := by
        have valuation_subring_integral : 0 < sc.T := by linarith
        have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.chain_edge_lengths_positive.le analytic_approx
        have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
          pow_le_of_le_one (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) (h1.trans he1) (by norm_num)
        have h3 : (sc.T ^ C)⁻¹ ≤ (((4 * sc.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) house_pow_le_pow_house
        exact sc.tau_le_bound_2.trans (h2.trans (h1.trans (he.trans h3)))
      have h_gamma_bound_3 : decreasing_truncated_sequence_prop sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
      have exp_nilpotent_intertiner : (Q₀ : ℝ) ≤ Real.exp (4 * sc.T) := by
        rw [← Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀) : (0 : ℝ) < Q₀)]
        exact Real.exp_le_exp.2 (by linarith)
      have h_extra_27 : integral_section_main cH sc g ((4 * sc.T) ^ (k + 1)) :=
        weight_preservation_under_threshold hW ((by linarith : sc.T ≤ 4 * sc.T).trans valuation_bound_9) house_pow_le_pow_house h_base_param_eq
      exact hH w (rescaled_structure sc k h_quadratic_form_lattice_bounds h_component_weight_3) g ((4 * sc.T) ^ (k + 1)) valuation_bound_9 le_rfl h_extra_27 hbG hτ term_dkpmwk a Q₀ h_gamma_bound_3 hon hle hQb exp_nilpotent_intertiner
