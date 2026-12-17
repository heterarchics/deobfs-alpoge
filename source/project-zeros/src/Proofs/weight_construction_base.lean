module
public import Proofs.weighted_sum_construction_3
public import Proofs.measurable_weight_properties
public import Proofs.geometric_grid_existence
public import Proofs.power_bound_estimates
public import Proofs.entropy_log_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.weight_construction_properties
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure spectral_character_approximation.normalization_structure.measurable_weight_properties

theorem base_case_property_weight_construction_properties (n : ℕ) : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem g_property_zero_weight (g : Parameters) : g.consistent_weighting (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem g_property_constructed_weight (g : Parameters) (f : ℕ → ℕ) : g.consistent_weighting (weighted_indicator_sum_sieve_approximation_2 g f) := by
  refine ⟨fun m i₀ _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold weighted_indicator_sum_sieve_approximation_2
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · by_cases hi : i = i₀
      · subst hi
        rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
        rfl
      · rw [Set.indicator_of_notMem (fun h => hi (additive_combinatorics_sieve.analytic_bounds_and_entropy.g_fiber_injective g h hμ)),
          Set.indicator_of_notMem (fun h => hi (additive_combinatorics_sieve.analytic_bounds_and_entropy.g_fiber_injective g h hμ'))]
    · rfl
  · unfold weighted_indicator_sum_sieve_approximation_2
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (Finset.mem_range.1 hi)) _
    · rfl

theorem conditional_weight_triple_property (g : Parameters) (f : ℕ → ℕ) {n : ℕ} (bilinear_form_neg_left : ∀ i, f i ≤ n) (p : Prop) [Decidable p] :
    decreasing_truncated_sequence_prop n (if p then (0 : ℕ → ℝ → ℝ≥0) else weighted_indicator_sum_sieve_approximation_2 g f) ∧
      g.consistent_weighting (if p then (0 : ℕ → ℝ → ℝ≥0) else weighted_indicator_sum_sieve_approximation_2 g f) ∧
      ∀ m μ, (if p then (0 : ℕ → ℝ → ℝ≥0) else weighted_indicator_sum_sieve_approximation_2 g f) m μ ≤ 1 := by
  split_ifs
  · exact ⟨base_case_property_weight_construction_properties n, g_property_zero_weight g, fun _ _ => by simp⟩
  · exact ⟨satisfies_measurable_weight_properties g bilinear_form_neg_left, g_property_constructed_weight g f, reindexed_value_bounded_by_one g f⟩

theorem mul_le_mul_of_three_nonneg {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ a') (h2 : b ≤ b')
    (h3 : c ≤ c') : a * b * c ≤ a' * b' * c' :=
  mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc (mul_nonneg (ha.trans h1) (hb.trans h2))

theorem exists_nat_between_powers {x E : ℝ} {k : ℕ} (hx : 1 ≤ x) (hE : 2 ≤ E) (h : x ≤ E ^ k) :
    ∃ m : ℕ, 0 < m ∧ x ≤ m ∧ (m : ℝ) ≤ E ^ (k + 1) := by
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr (by linarith), Nat.le_ceil x, ?_⟩
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)
  have desc_factor : 0 ≤ E ^ k := pow_nonneg (by linarith) k
  calc (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
    _ ≤ E * E ^ k := mul_le_mul hE h (by linarith) (by linarith)
    _ = E ^ (k + 1) := by ring

theorem log_le_kZ {m : ℕ} {Θ E : ℝ} {K : ℕ} (hE : E = Real.exp Θ) (hm : 0 < m) (h : (m : ℝ) ≤ E ^ K) :
    Real.log m ≤ K * Θ := by
  subst hE
  have := Real.log_le_log (by exact_mod_cast hm) h
  rwa [Real.log_pow, Real.log_exp] at this

theorem three_pow_r_mul_succ_le_exp_cube {r : ℕ} {Θ E : ℝ} (hr : (r : ℝ) ≤ Θ) (hE : E = Real.exp Θ) :
    (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := by
  subst hE
  have h2 : (r : ℝ) + 1 ≤ 2 ^ r := by
    have := Nat.lt_iff_add_one_le.mp (Nat.lt_two_pow_self (n := r))
    exact_mod_cast this
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have z_sub_x_ne_zero : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [h3]
    norm_num at z_sub_x_ne_zero
    linarith
  calc (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ 3 ^ r * 2 ^ r := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6 ^ r := by rw [← mul_pow]; norm_num
    _ ≤ Real.exp 3 ^ r := pow_le_pow_left₀ (by norm_num) reduction_coordinate_height_dichotomy r
    _ = Real.exp (r * 3) := (Real.exp_nat_mul 3 r).symm
    _ ≤ Real.exp (3 * Θ) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp Θ ^ 3 := by rw [← Real.exp_nat_mul]; norm_num

theorem exists_intermediate_moduli (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) : ∀ ce : ℕ, ∃ c K : ℕ, 1 ≤ K ∧
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), g.β⁻¹ ≤ sc.τ → integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    zmod_equidistribution_main.sieve_condition sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
    ∃ (q' q Q' Q q₀ : ℕ) (_ : NeZero q') (_ : NeZero q) (_ : NeZero Q') (_ : NeZero Q) (_ : NeZero q₀),
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧
      (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      (q' : ℝ) * sc.T ^ 10 ≤ Q' ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * sc.T ≤ sc.τ * q₀ ∧
      Real.log q' ≤ K * Θ ∧ Real.log q ≤ K * Θ ∧ Real.log Q' ≤ K * Θ ∧ Real.log Q ≤ K * Θ ∧
      Real.log q₀ ≤ K * Θ ∧
      Nonempty (w.field_sieve_data sc q (weighted_indicator_sum_sieve_approximation_2 g f)) ∧
      Nonempty (∀ α, w.field_sieve_data sc Q (truncated_weighted_sum_by_index g f r k α)) ∧
      Nonempty (∀ α, w.field_sieve_data sc Q (truncated_weighted_sum_above_index g f r (r - k) α)) ∧
      Nonempty (∀ α, w.field_sieve_data sc q₀ (normalized_composed_construction r k g f α)) := by
  intro ce
  obtain ⟨cF, hF⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence h_diff_implies_strict ce
  refine ⟨cF + 31, cF + 30, by omega, ?_⟩
  intro w sc g term_dkpmwk hW hG h_intro_param he Θ r k hr hk h_intro_51 r_le_theta hΘ h_third_3 h_sep beta_in_t f hf
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have g_nonzero_tau : 0 < sc.τ := sc.tau_positive_2
  have hτi : 0 ≤ sc.τ⁻¹ := inv_nonneg.mpr g_nonzero_tau.le
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB0 : 0 < g.β * sc.T := by linarith
  obtain ⟨E, h_e_def_3⟩ : ∃ E : ℝ, E = Real.exp Θ := ⟨_, rfl⟩
  have hE : Θ + 1 ≤ E := by rw [h_e_def_3]; exact Real.add_one_le_exp Θ
  have implies_euclidean_plane : (2 : ℝ) ≤ E := by linarith
  have fourier_parity : (1 : ℝ) ≤ E := by linarith
  have h_e_eq_zero : (0 : ℝ) ≤ E := by linarith
  have h_trunc_error_bound : ∀ a b : ℕ, a ≤ b → E ^ a ≤ E ^ b := fun a b h => pow_le_pow_right₀ fourier_parity h
  have desc_factor : ∀ a : ℕ, 1 ≤ E ^ a := fun a => one_le_pow₀ fourier_parity
  have h_sup_le_sup : g.β * sc.T ≤ E := by rw [h_e_def_3]; exact (Real.log_le_iff_le_exp hB0).mp beta_in_t
  have h_24 : sc.T ≤ E := by nlinarith
  have e_le_tau_pow : sc.τ⁻¹ ≤ E := ((inv_le_comm₀ g_nonzero_tau beta_ne_zero).mpr term_dkpmwk).trans (by nlinarith)
  have hYE : sc.Y ^ sc.n ≤ E := by
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · linarith
    · rw [h_e_def_3]
      refine (Real.log_le_iff_le_exp h).mp ?_
      rw [Real.log_pow]
      exact h_sep
  have t_plus_s1_ne : sc.T ^ 10 ≤ E ^ 10 := pow_le_pow_left₀ valuation_subring_integral.le h_24 10
  have power_nonneg_2 : 0 ≤ sc.T ^ 10 := pow_nonneg valuation_subring_integral.le 10
  have hD : (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := three_pow_r_mul_succ_le_exp_cube r_le_theta h_e_def_3
  have h_clearable_product : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) := by positivity
  have hA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E ^ (cF + 1) := by
    have h1 : (g.β * sc.T) ^ cF ≤ E ^ cF := pow_le_pow_left₀ hB0.le h_sup_le_sup cF
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E * E ^ cF :=
          (mul_le_mul_of_nonneg_right hYE (pow_nonneg hB0.le cF)).trans (mul_le_mul_of_nonneg_left h1 h_e_eq_zero)
      _ = E ^ (cF + 1) := by ring
  have hx1 : max (10 * sc.Y ^ sc.n * sc.T / sc.τ) 1 ≤ E ^ 4 := by
    refine max_le ?_ (desc_factor 4)
    rw [div_eq_mul_inv]
    have h1 : 10 * sc.Y ^ sc.n ≤ E * E := by
      nlinarith [mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ E by linarith) h_e_eq_zero]
    calc 10 * sc.Y ^ sc.n * sc.T * sc.τ⁻¹ ≤ (E * E) * sc.T * sc.τ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 valuation_subring_integral.le) hτi
      _ ≤ (E * E) * E * E := mul_le_mul_of_three_nonneg (mul_nonneg h_e_eq_zero h_e_eq_zero) valuation_subring_integral.le hτi le_rfl h_24 e_le_tau_pow
      _ = E ^ 4 := by ring
  obtain ⟨q', q_ne_zero_6, sep_poly_prop, q_prime_witness⟩ := exists_nat_between_powers (le_max_right _ _) implies_euclidean_plane hx1
  have q_nonneg : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have h := le_trans (le_max_left _ _) sep_poly_prop
    rw [div_le_iff₀ g_nonzero_tau] at h
    linarith
  have hx2 : max (max ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤
      E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (h_trunc_error_bound _ _ (by omega)))) (desc_factor _)
    calc (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
      _ ≤ E ^ (4 + 1) * E ^ 3 * E ^ 10 := mul_le_mul_of_three_nonneg q_nonneg h_clearable_product power_nonneg_2 q_prime_witness hD t_plus_s1_ne
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := h_trunc_error_bound _ _ (by omega)
  obtain ⟨q, zero_character_bounded_denominator, q_pair, h_q_exists_6⟩ := exists_nat_between_powers (le_max_right _ _) implies_euclidean_plane hx2
  have h2 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) q_pair
  have h_a_le_bound : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) q_pair
  have hx3 : max ((q' : ℝ) * sc.T ^ 10) 1 ≤ E ^ 15 := by
    refine max_le ?_ (desc_factor _)
    calc (q' : ℝ) * sc.T ^ 10 ≤ E ^ (4 + 1) * E ^ 10 := mul_le_mul q_prime_witness t_plus_s1_ne power_nonneg_2 (pow_nonneg h_e_eq_zero _)
      _ = E ^ 15 := by ring
  obtain ⟨Q', h_q_prime_pos_2, h_nat_between_powers_2, h_nat_between_powers⟩ := exists_nat_between_powers (le_max_right _ _) implies_euclidean_plane hx3
  have h_q_nonneg : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h3 : (q' : ℝ) * sc.T ^ 10 ≤ Q' := le_trans (le_max_left _ _) h_nat_between_powers_2
  have h_x_le_shift : max (max (max ((q : ℝ) * sc.T ^ 10) ((Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
      (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 29) := by
    refine max_le (max_le (max_le ?_ ?_) (hA.trans (h_trunc_error_bound _ _ (by omega)))) (desc_factor _)
    · calc (q : ℝ) * sc.T ^ 10 ≤ E ^ (cF + 18 + 1) * E ^ 10 :=
            mul_le_mul h_q_exists_6 t_plus_s1_ne power_nonneg_2 (pow_nonneg h_e_eq_zero _)
        _ = E ^ (cF + 29) := by ring
    · calc (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = Q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
        _ ≤ E ^ (15 + 1) * E ^ 3 * E ^ 10 := mul_le_mul_of_three_nonneg h_q_nonneg h_clearable_product power_nonneg_2 h_nat_between_powers hD t_plus_s1_ne
        _ = E ^ 29 := by ring
        _ ≤ E ^ (cF + 29) := h_trunc_error_bound _ _ (by omega)
  obtain ⟨Q, h_log_height_nonneg_2, hQx, sym_alg_map_eq⟩ := exists_nat_between_powers (le_max_right _ _) implies_euclidean_plane h_x_le_shift
  have h4 : (q : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h5 : (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h_aeval_eq_4 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQx
  have h_pow_five : max (max ((Q' : ℝ) * sc.T / sc.τ) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (h_trunc_error_bound _ _ (by omega)))) (desc_factor _)
    rw [div_eq_mul_inv]
    calc (Q' : ℝ) * sc.T * sc.τ⁻¹ ≤ E ^ (15 + 1) * E * E := mul_le_mul_of_three_nonneg h_q_nonneg valuation_subring_integral.le hτi h_nat_between_powers h_24 e_le_tau_pow
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := h_trunc_error_bound _ _ (by omega)
  obtain ⟨q₀, h_q0_2, h_nat_between, nat_between_powers⟩ := exists_nat_between_powers (le_max_right _ _) implies_euclidean_plane h_pow_five
  have reduction_coordinate_height_dichotomy : (Q' : ℝ) * sc.T ≤ sc.τ * q₀ := by
    have h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_nat_between
    rw [div_le_iff₀ g_nonzero_tau] at h
    linarith
  have h_y_power_bound : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_nat_between
  have l_ne_one : Real.log q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_kZ h_e_def_3 q_ne_zero_6 (q_prime_witness.trans (h_trunc_error_bound _ _ (by omega)))
  have linear_le_tower : Real.log q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_kZ h_e_def_3 zero_character_bounded_denominator (h_q_exists_6.trans (h_trunc_error_bound _ _ (by omega)))
  have h_witness_37 : Real.log Q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_kZ h_e_def_3 h_q_prime_pos_2 (h_nat_between_powers.trans (h_trunc_error_bound _ _ (by omega)))
  have log_4_le_3 : Real.log Q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_kZ h_e_def_3 h_log_height_nonneg_2 (sym_alg_map_eq.trans (h_trunc_error_bound _ _ (by omega)))
  have h_norm_bound_22 : Real.log q₀ ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_kZ h_e_def_3 h_q0_2 (nat_between_powers.trans (h_trunc_error_bound _ _ (by omega)))
  have opaque_proposition_trivial_proof : ((cF + 30 : ℕ) : ℝ) * Θ ≤ sc.T := by
    have hK : ((cF + 30 : ℕ) : ℝ) ≤ Θ ^ (cF + 30) := by
      have h2p : ((cF + 30 : ℕ) : ℝ) ≤ 2 ^ (cF + 30) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := cF + 30)).le
      exact h2p.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    calc ((cF + 30 : ℕ) : ℝ) * Θ ≤ Θ ^ (cF + 30) * Θ := mul_le_mul_of_nonneg_right hK (by linarith)
      _ = Θ ^ (cF + 31) := by ring
      _ ≤ sc.T := h_third_3
  have w_continuous_on : integral_section_main cF sc g sc.T := additive_combinatorics_sieve.power_and_inverse_bounds.downward_closing hW (by omega)
  have h_continuous_on_2 : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hB1 (by omega)).trans hG
  have left_kernel_of_one_minus_eps : ∀ (b : ℕ → ℝ → ℝ≥0) (m : ℕ) [NeZero m], decreasing_truncated_sequence_prop sc.n b → g.consistent_weighting b → (∀ j μ, b j μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ m → Real.log m ≤ ((cF + 30 : ℕ) : ℝ) * Θ →
      Nonempty (w.field_sieve_data sc m b) :=
    fun b m _ hb h_main_implication_2 hle hm hl => hF w sc g w_continuous_on h_continuous_on_2 he term_dkpmwk b m hb h_main_implication_2 hle hm (hl.trans opaque_proposition_trivial_proof)
  haveI : NeZero q := ⟨zero_character_bounded_denominator.ne'⟩
  haveI : NeZero Q := ⟨h_log_height_nonneg_2.ne'⟩
  haveI : NeZero q₀ := ⟨h_q0_2.ne'⟩
  refine ⟨q', q, Q', Q, q₀, ⟨q_ne_zero_6.ne'⟩, inferInstance, ⟨h_q_prime_pos_2.ne'⟩, inferInstance, inferInstance,
    h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, l_ne_one, linear_le_tower, h_witness_37, log_4_le_3, h_norm_bound_22,
    left_kernel_of_one_minus_eps _ q (satisfies_measurable_weight_properties g hf) (g_property_constructed_weight g f) (reindexed_value_bounded_by_one g f) h_a_le_bound linear_le_tower, ?_, ?_, ?_⟩
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := conditional_weight_triple_property g f hf ((α.2 : ℕ) < k)
    exact left_kernel_of_one_minus_eps (truncated_weighted_sum_by_index g f r k α) Q hs ho hl h_aeval_eq_4 log_4_le_3
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := conditional_weight_triple_property g f hf (r - k < (α.2 : ℕ))
    exact left_kernel_of_one_minus_eps (truncated_weighted_sum_above_index g f r (r - k) α) Q hs ho hl h_aeval_eq_4 log_4_le_3
  · exact ⟨fun α => Classical.choice (left_kernel_of_one_minus_eps (normalized_composed_construction r k g f α) q₀ (normalized_construction_satisfies_property k g hf α)
      (satisfies_property_measurable_weight_properties r k g f α) (le_one_measurable_weight_properties hr hk g f α) h_y_power_bound h_norm_bound_22)⟩

end spectral_character_approximation.normalization_structure.weight_construction_properties
