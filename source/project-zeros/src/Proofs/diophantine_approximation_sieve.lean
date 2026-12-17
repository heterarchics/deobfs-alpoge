module
public import Proofs.clipping_lemma
public import Proofs.zeta_approximation_smoothness
public import Proofs.geometric_grid_existence
public import Proofs.sieve_weight_fiber_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

private theorem partition_grid_properties {n m : ℕ} {g : Parameters} {a : ℕ → ℝ → ℝ≥0} {f : ℝ≥0 → ℝ≥0}
    (hf : Continuous f) (hmono : Monotone f) (h0 : f 0 = 0) (hle : ∀ x, f x ≤ x) (hmn : m ≤ n)
    (ha : decreasing_truncated_sequence_prop m a) (imaginary_part_inequality : ∀ j μ, a j μ ≤ 1) (hon : g.consistent_weighting a) :
    decreasing_truncated_sequence_prop m (fun j μ => f (a j μ)) ∧ decreasing_truncated_sequence_prop n (fun j μ => f (a j μ)) ∧ (∀ j μ, f (a j μ) ≤ 1) ∧
      g.consistent_weighting (fun j μ => f (a j μ)) ∧ ∀ j μ, f (a j μ) ≠ 0 → a j μ ≠ 0 := by
  have hs : decreasing_truncated_sequence_prop m (fun j μ => f (a j μ)) := by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
    refine ⟨fun j => hf.measurable.comp (hm j), ⟨f B, fun j μ => hmono (hB j μ)⟩,
      fun j μ => hmono (hd j μ), fun j hj => ?_⟩
    funext μ
    simp [hz j hj, h0]
  refine ⟨hs, ⟨hs.1, hs.2.1, hs.2.2.1, fun j hj => hs.2.2.2 j (hmn.trans hj)⟩,
    fun j μ => (hle _).trans (imaginary_part_inequality j μ),
    ⟨fun j i hi μ hμ μ' hμ' => congrArg f (hon.1 j i hi μ hμ μ' hμ'),
      fun j μ hμ => by simp only [hon.2 j μ hμ, h0]⟩,
    fun j μ h h' => h (by rw [h', h0])⟩

private theorem power_of_two_approximation {x : ℝ} (hx : 1 ≤ x) : ∃ k : ℕ, x ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 * x := by
  classical
  have hex : ∃ k : ℕ, x ≤ 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | k
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ k < x := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

private theorem divisor_of_power_of_two_near_bound {q' : ℕ} (hq' : ∃ e' : ℕ, q' = 2 ^ e') {X A : ℝ} (hX : 1 ≤ X)
    (hA : 1 ≤ A) (h : 2 * X * A ≤ q') :
    ∃ d : ℕ, 0 < d ∧ d ∣ q' ∧ X ≤ d ∧ (d : ℝ) * A ≤ q' := by
  obtain ⟨e', rfl⟩ := hq'
  obtain ⟨k, from_membership, transfer_prop_a⟩ := power_of_two_approximation hX
  push_cast at h
  have h_analytic_2 : 2 * X ≤ 2 * X * A := le_mul_of_one_le_right (by linarith) hA
  refine ⟨2 ^ k, by positivity, ?_, by exact_mod_cast from_membership, ?_⟩
  · apply Nat.pow_dvd_pow
    have hk : (2 : ℝ) ^ k ≤ 2 ^ e' := by linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hk
  · push_cast
    have h_poly_coeff_nonneg : 0 ≤ A := by linarith
    calc (2 : ℝ) ^ k * A ≤ 2 * X * A := mul_le_mul_of_nonneg_right transfer_prop_a h_poly_coeff_nonneg
      _ ≤ 2 ^ e' := h

private theorem root_bound_for_large_T {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have valuation_subring_integral : 0 ≤ T := le_trans (by positivity) hT
  obtain ⟨x, h_x_def⟩ : ∃ x : ℝ, x = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← h_x_def]
  have hx0 : 0 ≤ x := h_x_def ▸ Real.rpow_nonneg valuation_subring_integral _
  have hx : T = x ^ (1000 : ℕ) := by
    rw [h_x_def, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]
    norm_num
  have h_x_le_shift : 4 ≤ x := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : x ^ (1000 : ℕ) < 4 ^ (1000 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : (4 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (5000 : ℕ) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) 1000).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (h1.trans_le (h2.trans hT)).ne hx.symm
  have h3 : x ^ 2 ≤ x ^ (1000 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : 4 * x ≤ x ^ 2 := by nlinarith
  linarith

theorem main_diophantine_approximation_result_sieve_weight_fiber_structure (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c : ℕ,
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g → integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
      zmod_equidistribution_main.sieve_condition sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → decreasing_truncated_sequence_prop m a → (∀ j μ, a j μ ≤ 1) → g.consistent_weighting a →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ 2 * (1 - 1 / sc.T) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i) →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.field_sieve_data sc q' a) (J' : w.field_sieve_data sc q' fun m μ => a m μ - 1 / 2),
      corner_distance_structure (scale_tower (1 / 2) J.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) J'.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 4) := by
  obtain ⟨cH, hH⟩ := spectral_character_approximation.zmod_equidistribution_main.clipping_lemma
  obtain ⟨cG, hG⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.main_theorem_zeta_smoothness h_diff_implies_strict
  refine ⟨cG, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence h_diff_implies_strict ce
  obtain ⟨cc, hcF, h_cc_bound, eval_sum_result⟩ : ∃ cc : ℕ, cF ≤ cc ∧ cG + cH + 1 ≤ cc ∧ 10 ≤ cc :=
    ⟨max (max cF (cG + cH + 1)) 10, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have power_series_homogenized_eval : cG ≤ cc := by omega
  refine ⟨cc, ?_⟩
  intro w sc g hR hW h_continuous_on_2 h_omega_tends_zero he a m hm ha imaginary_part_inequality hon l L h_lift_mem_span exp_nilpotent_intertiner h_ball_bound_2 q q' _ _ h_aux_4 h_q_3 nonvanishing_log_representation h_nonvanishing_6 J J'
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 ≤ sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) hW.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have pow_le_pow_scaled : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left valuation_subring_integral one_le_exp_beta
  have h_pow_lt_one := sieve_context_lower_bounds sc
  have h_one_le_pow_17 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_pos_10 : 0 ≤ sc.Y ^ sc.n := by linarith
  have fin_succ_lt : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (by norm_num) (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hm)
  have h_radius : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_l_eq_q : 0 ≤ Real.log q' := Real.log_nonneg h_radius
  have hlq : 0 ≤ Real.log q := Real.log_nonneg integral_valued_implies_bounded_denominator
  have h_j_bound_2 := root_bound_for_large_T h_omega_tends_zero.1
  have h_log_inverse_eq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_bound_72 : Real.log q' ≤ sc.T / 4 := by linarith
  have log_q_le_sc_2 : Real.log q ≤ sc.T := by linarith
  have h_log_bound_144 : Real.log q' ≤ sc.T := by linarith
  have h_pow_trace_bound : (2 : ℝ) ^ m * sc.T ^ cc ≤ q' :=
    calc (2 : ℝ) ^ m * sc.T ^ cc ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ cc :=
          mul_le_mul fin_succ_lt (pow_le_pow_left₀ valuation_subring_integral pow_le_pow_scaled cc) (by positivity) h_pos_10
      _ ≤ q' := h_nonvanishing_6
  have t_plus_s1_ne : sc.T ^ 10 ≤ (q' : ℝ) :=
    calc sc.T ^ 10 ≤ sc.T ^ cc := pow_le_pow_right₀ analytic_approx eval_sum_result
      _ ≤ (2 : ℝ) ^ m * sc.T ^ cc := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ q' := h_pow_trace_bound
  have approximation_bound_4 : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ q' * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ analytic_approx)
    linarith
  have nat_mul_cast : ((q * q' : ℕ) : ℝ) = (q : ℝ) * q' := by push_cast; ring
  have h_q_le_product : (q' : ℝ) ≤ ((q * q' : ℕ) : ℝ) := by
    rw [nat_mul_cast]; exact le_mul_of_one_le_left (by linarith) integral_valued_implies_bounded_denominator
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * q' : ℕ) : ℝ) := by
    rw [nat_mul_cast]; exact mul_le_mul_of_nonneg_left t_plus_s1_ne (by linarith)
  have h_log_split : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [nat_mul_cast, Real.log_mul (lt_of_lt_of_le one_pos integral_valued_implies_bounded_denominator).ne' (lt_of_lt_of_le one_pos h_radius).ne']
    linarith
  have log_qq_le_t : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T := by linarith
  have h_main_hypothesis_4 : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], decreasing_truncated_sequence_prop sc.n b → g.consistent_weighting b →
      (∀ j μ, b j μ ≤ 1) → (q' : ℝ) ≤ Q → Real.log Q ≤ sc.T → Nonempty (w.field_sieve_data sc Q b) := by
    intro b Q _ hb hbt hb1 hQ h_l_bound
    exact hF w sc g (downward_closing hcF hW) ((pow_le_pow_right₀ beta_in_t hcF).trans h_continuous_on_2) he hR.1.2 b Q hb hbt hb1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t hcF) h_pos_10).trans (h_nonvanishing_6.trans hQ)) h_l_bound
  have h_trunc_bound : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], decreasing_truncated_sequence_prop m b → (∀ j μ, b j μ ≤ 1) →
      g.consistent_weighting b → (∀ j μ, b j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i) →
      (2 : ℝ) ^ m * sc.T ^ cG ≤ Q → Real.log Q ≤ sc.T / 4 →
      ∃ ζ : spectral_character_approximation.structure_with_cell_distance_bound w sc Q b, spectral_character_approximation.zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro b Q _ hb hb1 hbt hbw hQ h_l_bound
    exact hG w sc g hR ((pow_le_pow_right₀ beta_in_t power_series_homogenized_eval).trans h_continuous_on_2) 2 Nat.prime_two
      (by exact_mod_cast (show (2 : ℝ) ≤ sc.T by linarith)) l L h_lift_mem_span (by exact_mod_cast exp_nilpotent_intertiner) b m hm hb hb1
      hbt hbw Q (by exact_mod_cast hQ) h_l_bound
  have h_decreasing_trunc_2 : decreasing_truncated_sequence_prop sc.n a := ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (hm.trans hj)⟩
  obtain ⟨h_partition_grid_2, h_partition_2, h_partition_prop, grid_property, partition_grid_last⟩ := partition_grid_properties (n := sc.n)
    (f := fun x : ℝ≥0 => min x (1 / 2)) (by fun_prop) (fun x y h => min_le_min_right _ h)
    (min_eq_left zero_le) (fun x => min_le_left _ _) hm ha imaginary_part_inequality hon
  obtain ⟨-, grid_partition_prop_2, grid_partition_prop_3, grid_partition_prop, -⟩ := partition_grid_properties (n := sc.n)
    (f := fun x : ℝ≥0 => x - 1 / 2) (by fun_prop) (fun x y h => tsub_le_tsub_right h _)
    (zero_tsub _) (fun x => tsub_le_self) hm ha imaginary_part_inequality hon
  have h_half_mul_bound : ∀ x : ℝ≥0, (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ x := by
    intro x
    calc (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ (1 / 2 : ℝ≥0) * (x + x) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _)) zero_le
      _ = x := by rw [← two_mul, ← mul_assoc]; norm_num
  obtain ⟨h_partition, h_partition_prop_2, grid_partition, h_partition_grid, h_partition_property⟩ := partition_grid_properties (n := sc.n)
    (f := fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x (1 / 2))) (by fun_prop)
    (fun x y h => mul_le_mul_of_nonneg_left (add_le_add h (min_le_min_right _ h)) zero_le)
    (by show (1 / 2 : ℝ≥0) * (0 + min 0 (1 / 2)) = 0; rw [min_eq_left zero_le]; simp) h_half_mul_bound
    hm ha imaginary_part_inequality hon
  have half_smul_eq : ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))) =
      fun j μ => (1 / 2 : ℝ≥0) * (a j μ + min (a j μ) (1 / 2)) := rfl
  have hX1 : (1 : ℝ) ≤ 2 ^ m * sc.T ^ cG :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ analytic_approx)
  have h_choose_6 : 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH ≤ q' := by
    have h1 : sc.T ^ (cG + cH + 1) ≤ sc.T ^ cc := pow_le_pow_right₀ analytic_approx h_cc_bound
    have h2 : sc.T ^ (cG + cH + 1) = sc.T ^ cG * sc.T ^ cH * sc.T := by rw [pow_succ, pow_add]
    have h3 : 0 ≤ sc.T ^ cG * sc.T ^ cH := by positivity
    have h5 : sc.T ^ cG * sc.T ^ cH * 2 ≤ sc.T ^ cG * sc.T ^ cH * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) h3
    have reduction_coordinate_height_dichotomy : 2 * (sc.T ^ cG * sc.T ^ cH) ≤ sc.T ^ cc := by linarith
    calc 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH = 2 ^ m * (2 * (sc.T ^ cG * sc.T ^ cH)) := by ring
      _ ≤ 2 ^ m * sc.T ^ cc := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy (by positivity)
      _ ≤ q' := h_pow_trace_bound
  obtain ⟨d, moller_character_formula, h_q_in_omega_set, h_deriv_continuous, h_val_nonneg⟩ := divisor_of_power_of_two_near_bound h_aux_4 hX1 (one_le_pow₀ analytic_approx) h_choose_6
  have : NeZero d := ⟨moller_character_formula.ne'⟩
  have : NeZero (q * q') := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne q')⟩
  have h_le_q : (d : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ analytic_approx)) h_val_nonneg
  have h_scale_bound_10 : (2 : ℝ) ^ m * sc.T ^ cG ≤ q' := h_deriv_continuous.trans h_le_q
  have log_le_id : Real.log d ≤ sc.T / 4 :=
    (Real.log_le_log (by exact_mod_cast moller_character_formula) h_le_q).trans h_log_bound_72
  have h_min_nonzero_cover : ∀ j μ, min (a j μ) (1 / 2 : ℝ≥0) ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i :=
    fun j μ h => h_ball_bound_2 j μ (partition_grid_last j μ h)
  have h_nonempty_approx : Nonempty (w.field_sieve_data sc q ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0)))) := by
    rw [half_smul_eq]
    exact h_main_hypothesis_4 _ q h_partition_prop_2 h_partition_grid grid_partition approximation_bound_4 log_q_le_sc_2
  have h_exists_structure : ∃ ζ : spectral_character_approximation.structure_with_cell_distance_bound w sc q' ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))),
      spectral_character_approximation.zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    rw [half_smul_eq]
    exact h_trunc_bound _ q' h_partition grid_partition h_partition_grid (fun j μ h => h_ball_bound_2 j μ (h_partition_property j μ h)) h_scale_bound_10 h_log_bound_72
  exact hH (w := w) (sc := sc) (q := q') (q' := d) (Q := q) (a := a) (θ := 1 / 2) h_omega_tends_zero (by norm_num) h_q_in_omega_set h_val_nonneg
    h_q_3 h_log_inverse_eq (h_main_hypothesis_4 a q h_decreasing_trunc_2 hon imaginary_part_inequality approximation_bound_4 log_q_le_sc_2) (h_main_hypothesis_4 _ q h_partition_2 grid_property h_partition_prop approximation_bound_4 log_q_le_sc_2)
    (h_main_hypothesis_4 _ q grid_partition_prop_2 grid_partition_prop grid_partition_prop_3 approximation_bound_4 log_q_le_sc_2) (h_trunc_bound _ d h_partition_grid_2 h_partition_prop grid_property h_min_nonzero_cover h_deriv_continuous log_le_id)
    (Q₂ := q * q') hQ₂ h_log_split (h_main_hypothesis_4 a (q * q') h_decreasing_trunc_2 hon imaginary_part_inequality h_q_le_product log_qq_le_t)
    (h_main_hypothesis_4 _ (q * q') h_partition_2 grid_property h_partition_prop h_q_le_product log_qq_le_t) h_nonempty_approx h_exists_structure
    (h_main_hypothesis_4 _ q' h_partition_2 grid_property h_partition_prop le_rfl h_log_bound_144) J J'

end spectral_character_approximation.normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure
