module
public import Proofs.additive_combinatorics_sieve_11
import Proofs.bilinear_integral_bound
import Proofs.sieve_weighted_measure
import Proofs.sieve_constant_bounds
import Proofs.admissible_witness_existence
import Proofs.gauss_sum_bounds
import Proofs.approximate_linear_combination
import Proofs.weighted_integral_cone
import Proofs.cone_lower_bounds
import Proofs.transport_shift_bounds
import Proofs.measurable_smoothed_bound
import Proofs.midpoint_distance_inequalities
import Proofs.interval_indicator_sum
import Proofs.trunc_indicator_sum
import Proofs.entropy_zmod_bound
import Proofs.katet_midpoint_bound

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem binary_sum_eq_add {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u : Fin 2 → X) :
    span_of_finset_pairwise Finset.univ u = u 0 ⊞₂ u 1 := by
  unfold span_of_finset_pairwise
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (show (Finset.univ : Finset (Fin 2)).toList.length = 2 by simp)
  have hnd : (Finset.univ : Finset (Fin 2)).toList.Nodup := Finset.nodup_toList _
  rw [hab] at hnd ⊢
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, op_zero_right]
  have kernel_nonzero_2 : a ≠ b := by simpa using hnd
  fin_cases a <;> fin_cases b <;> simp_all [op_commutativity]

theorem main_construction_data_additive_combinatorics_sieve.field_sieve_data.transport_function_equality (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (h : a = a')
    (J : w.field_sieve_data sc q a) : ∃ J' : w.field_sieve_data sc q a', J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem Loc.comp' {Γ Δ : Type} {Z : product_finite_type → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (fun ω => f (Z ω)) := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => by simp only [hI hxy]⟩

theorem large_parametric_inequalities (cH cF m c : ℕ) (h_m_def : m = 20 * cF + 60)
    (h_c_def_4 : c = 1000 * (m + 1) * (cH + 1) * (cF + 1)) (sc : sieve_parameter_context) (g : Parameters) (sieve_card_bound : main_hypothesis_bundle_main_sieve_estimate c sc g)
    (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T) (L : ℕ) (amf_construction : flat_sequence g L) (iA exponential_map_definition : ℕ) (hK : g.K ≤ 2 * L)
    (hypothesis_ref : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)) (h_one_le_pow_13 : L ≤ iA) (h_compat : iA ≤ exponential_map_definition) (htA : exponential_map_definition ≤ g.K)
    (h_locally_finite_type_3 : ∀ i, iA ≤ i → i < exponential_map_definition → amf_construction.amf_construction i = 1) (h_f_ne_zero_2 : ∀ i, exponential_map_definition ≤ i → amf_construction.amf_construction i = 0) (val_3 : amf_construction.n ≤ sc.n)
    (n' b k : ℕ) (z : ℝ) (hn' : amf_construction.n ≤ n') (hk : n' + b ≤ k) (hb : sc.T ^ c ≤ (q₀ : ℝ) ^ b)
    (h_scale_bound_3 : sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n') (h_k_lt_z : k * Real.log q₀ ≤ z) (hypothesis_z : z ≤ sc.T)
    (bounding_function_computation_height_and_lattice_definitions rho_image_in_ball_2 : ℕ) [NeZero bounding_function_computation_height_and_lattice_definitions] [NeZero rho_image_in_ball_2] (h_coeff_bounded : bounding_function_computation_height_and_lattice_definitions = (q₀ : ℕ) ^ (n' + b)) (h_choose_property : rho_image_in_ball_2 = (q₀ : ℕ) ^ k)
    (height_product_bound_height_invariance_and_dependence : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ rho_image_in_ball_2) :
    ((100 : ℝ) ≤ sc.T) ∧
    ((1 : ℝ) ≤ sc.T) ∧
    ((0 : ℝ) < sc.T) ∧
    (0 < g.β) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c) ∧
    (1 ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c) ∧
    (m ≤ c) ∧
    (m * cH ≤ c) ∧
    ((1 : ℝ) ≤ g.β) ∧
    ((1 : ℝ) ≤ g.β * sc.T) ∧
    (sc.T ≤ g.β * sc.T) ∧
    (g.β ≤ g.β * sc.T) ∧
    (∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b) ∧
    (∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b) ∧
    (∀ {a : ℕ}, a ≤ c → sc.T ^ a ≤ g.β) ∧
    (sc.lo ≤ sc.Y) ∧
    (Real.log sc.Y ≤ sc.T) ∧
    (Real.log g.β ≤ sc.T) ∧
    (0 < sc.e) ∧
    (sc.T ≤ sc.G) ∧
    (1 ≤ m) ∧
    (60 ≤ m) ∧
    (20 * cF + 60 ≤ m) ∧
    (0 < (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ sc.T ^ m) ∧
    (sc.e ≤ (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((1 : ℝ) ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((7 : ℝ) ≤ sc.Y) ∧
    ((1 : ℝ) ≤ sc.Y) ∧
    ((sc.n : ℝ) ≤ sc.T) ∧
    ((rho_image_in_ball_2 : ℝ) = (q₀ : ℝ) ^ k) ∧
    ((1 : ℝ) ≤ (q₀ : ℝ)) ∧
    (Real.log rho_image_in_ball_2 ≤ sc.T) ∧
    ((0 : ℝ) < rho_image_in_ball_2) ∧
    ((rho_image_in_ball_2 : ℝ) ≤ Real.exp sc.T) ∧
    (sc.Y ≤ sc.Y ^ sc.n) ∧
    (∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * sc.T) ^ a ≤ rho_image_in_ball_2) ∧
    ((10 : ℝ) ^ 6 ≤ sc.T ^ 3) ∧
    (∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * sc.T ^ j ≤ sc.T ^ p) ∧
    (∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (sc.T ^ p)⁻¹ → C * x * sc.T ^ j ≤ 1) ∧
    (sc.T ≤ sc.Y) ∧
    ((g.K : ℝ) * g.η ≤ Real.log sc.T) ∧
    ((sc.n : ℝ) * (g.K * g.η) ≤ sc.T) ∧
    ((g.K : ℝ) * g.η ≤ sc.T) ∧
    (g.β * sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    (sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    ((g.β * sc.T ^ m) ^ cH ≤ (g.β * sc.T) ^ (m * cH)) ∧
    (sc.e * sc.T ^ m ≤ 1) ∧
    (m + 22 ≤ c) ∧
    ((1 : ℝ) ≤ sc.T ^ 22) ∧
    ((sc.T ^ 22 * ((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m)) ^ 20 ≤ sc.ω.Λ) ∧
    (((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m) ^ 20 ≤ sc.ω.Λ) ∧
    (g.β⁻¹ ≤ ((sc.T ^ m)⁻¹ / sc.T) ^ 4) ∧
    ((sc.T ^ m) ^ cH ≤ g.β) ∧
    ((g.β * sc.T) ^ (m * cH) ≤ (g.β * sc.T) ^ c) ∧
    (∀ {ζ : ℝ}, (sc.T ^ c)⁻¹ ≤ ζ → sc.ω.frame_prop_condition ⌊sc.lo⌋₊ ζ) ∧
    (decreasing_truncated_sequence_prop 1 (g.interval_indicator_sum iA exponential_map_definition)) ∧
    (g.consistent_weighting (g.interval_indicator_sum iA exponential_map_definition)) ∧
    (∀ m μ, g.interval_indicator_sum iA exponential_map_definition m μ ≤ 1) ∧
    (10 * g.β ≤ (g.β * sc.T) ^ c) ∧
    ((10 : ℝ) ≤ sc.T ^ c) ∧
    (10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n') ∧
    ((bounding_function_computation_height_and_lattice_definitions : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b) ∧
    (10 * g.β * sc.Y ≤ bounding_function_computation_height_and_lattice_definitions) ∧
    (sc.T ≤ sc.T ^ 20) ∧
    (sc.T ^ 20 ≤ (10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    (120 * sc.T ^ 20 ≤ sc.T ^ m) ∧
    ((120 * (sc.T ^ m)⁻¹) ≤ 1 / sc.T ^ 20) ∧
    (g.β⁻¹ ≤ ((120 * (sc.T ^ m)⁻¹) / sc.T ^ 20) ^ 4) ∧
    (((10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH)) / (120 * (sc.T ^ m)⁻¹)) ^ 20 ≤ sc.ω.Λ) := by
  set T := sc.T with ht_def
  set extract_a_component_from_tuple : ℝ := (T ^ m)⁻¹ with h_approx_main
  set automorphic_function_with_character : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with h_extra_prop
  have mono_estimates := sieve_card_bound
  obtain ⟨⟨he, h_tau_fixed_2⟩, opaque_proposition_trivial_proof, k_eta_bound_2, h_bound_122, term_vdaxts, card_prod_le_nb, term_vhdacr, volume_real_thin_eq, h_bound_plus_kappa⟩ := mono_estimates
  have h_sc_lower_bound : (100 : ℝ) ≤ T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have hce : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c := by
    intro a ha
    rw [h_c_def_4]
    exact ha.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := hce (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have obtain_pair_3 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c := fun ha => hce (Nat.mul_le_mul_right _ ha)
  have h_first_component : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c :=
    fun ha => (Nat.le_mul_of_pos_right _ (Nat.succ_pos cH)).trans (obtain_pair_3 ha)
  have unitary_inverse_product : m ≤ c := h_first_component (by omega)
  have unitary_property : m * cH ≤ c := (Nat.mul_le_mul_left m (Nat.le_succ cH)).trans (obtain_pair_3 (by omega))
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
  have hX1 : (1 : ℝ) ≤ g.β * T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have mul_support_subset : T ≤ g.β * T := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
  have h_unitary_cond : g.β ≤ g.β * T := le_mul_of_one_le_right beta_ne_zero.le analytic_approx
  have t_pow_le_truncation : ∀ {a b : ℕ}, a ≤ b → T ^ a ≤ T ^ b := fun h => pow_le_pow_right₀ analytic_approx h
  have h_homogeneous_2 : ∀ {a b : ℕ}, a ≤ b → (g.β * T) ^ a ≤ (g.β * T) ^ b := fun h => pow_le_pow_right₀ hX1 h
  have h_remaining_29 : ∀ {a : ℕ}, a ≤ c → T ^ a ≤ g.β := fun h => (t_pow_le_truncation h).trans h_bound_122
  have h_lo_bounded : sc.lo ≤ sc.Y := sc.lo_bounded_by_Y
  have sc_t_lower_bound : Real.log sc.Y ≤ T := sc.log_Y_leq_T
  have log_beta_bound : Real.log g.β ≤ T := log_beta_le_T hc1 sieve_card_bound
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have subordinate_pair : T ≤ sc.G := sc.t_upper_bound
  have hm1 : 1 ≤ m := by omega
  have h_product_lower_bound_2 : 60 ≤ m := by omega
  have isderm_implies_homogeneity : 20 * cF + 60 ≤ m := by omega
  have chain_edge_pos : 0 < extract_a_component_from_tuple := by simp only [h_approx_main]; positivity
  have hTm : T ≤ T ^ m := by simpa using t_pow_le_truncation hm1
  have hee : sc.e ≤ extract_a_component_from_tuple := he.trans (by simp only [h_approx_main]; exact inv_anti₀ (by positivity) (t_pow_le_truncation unitary_inverse_product))
  have h_sum_bound_delta_pow : T ≤ automorphic_function_with_character := le_max_of_le_left subordinate_pair
  have h_one_le_g : (1 : ℝ) ≤ automorphic_function_with_character := le_trans analytic_approx h_sum_bound_delta_pow
  have h_pow_lt_one : (7 : ℝ) ≤ sc.Y := sc.Y_lower_bound_seven
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := by linarith
  have norm_eq_self_2 : (sc.n : ℝ) ≤ T := sc.n_leq_T
  have q_zero_pow_k : (rho_image_in_ball_2 : ℝ) = (q₀ : ℝ) ^ k := by rw [h_choose_property]; push_cast; ring
  have h_q0_ge_one : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have h_hgq : Real.log rho_image_in_ball_2 ≤ T := by
    rw [q_zero_pow_k, Real.log_pow]
    exact h_k_lt_z.trans hypothesis_z
  have h_rho_pos_2 : (0 : ℝ) < rho_image_in_ball_2 := by rw [q_zero_pow_k]; positivity
  have h_trans : (rho_image_in_ball_2 : ℝ) ≤ Real.exp T := by
    rw [← Real.exp_log h_rho_pos_2]; exact Real.exp_le_exp.mpr h_hgq
  have h_strict_witness : sc.Y ≤ sc.Y ^ sc.n := by
    simpa using pow_le_pow_right₀ h_r_bound_le_qy sc.n_at_least_one
  have h_rho_bound_8 : ∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * T) ^ a ≤ rho_image_in_ball_2 := by
    intro a ha
    refine le_trans ?_ height_product_bound_height_invariance_and_dependence
    have h1 : (g.β * T) ^ a ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
      h_homogeneous_2 (ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    exact mul_le_mul h_strict_witness h1 (by positivity) (by positivity)
  have implies_chain_step : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) h_sc_lower_bound 3
  have h_det_norm_lower_bound : ∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * T ^ j ≤ T ^ p := by
    intro j p C h_nonneg_4 hC
    calc C * T ^ j ≤ T ^ 3 * T ^ j := mul_le_mul_of_nonneg_right (hC.trans implies_chain_step) (by positivity)
      _ = T ^ (j + 3) := by ring
      _ ≤ T ^ p := t_pow_le_truncation h_nonneg_4
  have h_exact_bound : ∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (T ^ p)⁻¹ →
      C * x * T ^ j ≤ 1 := by
    intro j p C x h_nonneg_4 hC valuation_compat_3 hx0 hx
    have h1 := h_det_norm_lower_bound h_nonneg_4 hC
    have h_cd_positive : 0 < T ^ p := by positivity
    calc C * x * T ^ j = x * (C * T ^ j) := by ring
      _ ≤ (T ^ p)⁻¹ * T ^ p := mul_le_mul hx h1 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ h_cd_positive.ne'
  have hTY : T ≤ sc.Y := mul_support_subset.trans ((by simpa using h_homogeneous_2 hc1 : g.β * T ≤ (g.β * T) ^ c).trans (term_vdaxts.trans h_lo_bounded))
  have h_log_lower_bound_9 : (g.K : ℝ) * g.η ≤ Real.log T := (Real.le_log_iff_exp_le valuation_subring_integral).mpr k_eta_bound_2
  have sc_mul_gk_le_s : (sc.n : ℝ) * (g.K * g.η) ≤ T := by
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (h_log_lower_bound_9.trans (Real.log_le_log valuation_subring_integral hTY)) (by positivity)
      _ ≤ T := sc.log_bound_34
  have h_one_mul : (g.K : ℝ) * g.η ≤ T := h_log_lower_bound_9.trans ((Real.log_le_sub_one_of_pos valuation_subring_integral).trans (by linarith only [valuation_subring_integral]))
  have beta_pow_bound_2 : g.β * T ^ m ≤ (g.β * T) ^ m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by omega)) (by positivity)
  have h_pow_le_pow_11 : T ^ m ≤ (g.β * T) ^ m := pow_le_pow_left₀ valuation_subring_integral.le mul_support_subset m
  have h_chain_le : (g.β * T ^ m) ^ cH ≤ (g.β * T) ^ (m * cH) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) beta_pow_bound_2 cH
  have h_bound_34 : sc.e * T ^ m ≤ 1 := by
    have h := hee
    rw [h_approx_main, le_inv_comm₀ he0 (by positivity)] at h
    calc sc.e * T ^ m ≤ sc.e * sc.e⁻¹ := mul_le_mul_of_nonneg_left h he0.le
      _ = 1 := mul_inv_cancel₀ he0.ne'
  have h_mult_eq_one : m + 22 ≤ c := h_first_component (by omega)
  have two_t_le_t_sq : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ analytic_approx
  have h_power_bound_29 : (T ^ 22 * (automorphic_function_with_character * T ^ m)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * T ^ m) ^ cH) with h | h
    · rw [h_extra_prop, max_eq_right h]
      have pow_le_pow_bound_3 : T ^ 22 ≤ (g.β * T) ^ 22 := pow_le_pow_left₀ valuation_subring_integral.le mul_support_subset 22
      have exp_nilpotent_intertiner : 20 * (22 + m * cH + m) ≤ c := by
        have h1 : 22 + m * cH + m ≤ (m + 22) * (cH + 1) := by
          rw [show (m + 22) * (cH + 1) = m * cH + m + 22 * cH + 22 by ring]
          generalize m * cH = x
          omega
        calc 20 * (22 + m * cH + m) ≤ 20 * ((m + 22) * (cH + 1)) := Nat.mul_le_mul_left 20 h1
          _ = (20 * (m + 22)) * (cH + 1) := by ring
          _ ≤ c := obtain_pair_3 (by omega)
      calc (T ^ 22 * ((g.β * T ^ m) ^ cH * T ^ m)) ^ 20
          ≤ ((g.β * T) ^ 22 * ((g.β * T) ^ (m * cH) * (g.β * T) ^ m)) ^ 20 := by gcongr
        _ = (g.β * T) ^ (20 * (22 + m * cH + m)) := by ring
        _ ≤ (g.β * T) ^ c := h_homogeneous_2 exp_nilpotent_intertiner
        _ ≤ sc.ω.Λ := card_prod_le_nb
    · rw [h_extra_prop, max_eq_left h]
      have h_min_spec : 0 ≤ sc.G := by linarith only [subordinate_pair, analytic_approx]
      have h_ramification_tower : sc.e * (T ^ 22 * T ^ m) ≤ 1 := by
        have h1 : T ^ 22 * T ^ m = T ^ (m + 22) := by ring
        rw [h1]
        have h2 : sc.e ≤ (T ^ (m + 22))⁻¹ := he.trans (inv_anti₀ (by positivity) (t_pow_le_truncation h_mult_eq_one))
        calc sc.e * T ^ (m + 22) ≤ (T ^ (m + 22))⁻¹ * T ^ (m + 22) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      calc (T ^ 22 * (sc.G * T ^ m)) ^ 20 ≤ (sc.G / sc.e) ^ 20 := by
            gcongr
            rw [le_div_iff₀ he0]
            calc T ^ 22 * (sc.G * T ^ m) * sc.e = sc.G * (sc.e * (T ^ 22 * T ^ m)) := by ring
              _ ≤ sc.G * 1 := mul_le_mul_of_nonneg_left h_ramification_tower h_min_spec
              _ = sc.G := mul_one _
        _ ≤ sc.ω.Λ := sc.scale_bound
  have h_div_inv : (automorphic_function_with_character * T ^ m) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_power_bound_29
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) two_t_le_t_sq) 20
  have h_cont_within : g.β⁻¹ ≤ (extract_a_component_from_tuple / T) ^ 4 := by
    have h : T ^ (4 * (m + 1)) ≤ g.β := h_remaining_29 (h_first_component (by omega))
    have h_component_weight_3 : (extract_a_component_from_tuple / T) ^ 4 = (T ^ (4 * (m + 1)))⁻¹ := by
      rw [h_approx_main]; field_simp; ring
    rw [h_component_weight_3]; exact inv_anti₀ (by positivity) h
  have h_order_cond : (T ^ m) ^ cH ≤ g.β := by
    rw [← pow_mul]; exact h_remaining_29 unitary_property
  have h_chain_link : (g.β * T) ^ (m * cH) ≤ (g.β * T) ^ c := h_homogeneous_2 unitary_property
  have h_ideal_approx : ∀ {ζ : ℝ}, (T ^ c)⁻¹ ≤ ζ → sc.ω.frame_prop_condition ⌊sc.lo⌋₊ ζ := by
    intro ζ hζ P hP
    refine ⟨(volume_real_thin_eq P hP).1, (volume_real_thin_eq P hP).2.trans ?_⟩
    gcongr
  have h_approximation_bound_2 : decreasing_truncated_sequence_prop 1 (g.interval_indicator_sum iA exponential_map_definition) := by
    rw [← g.eq_additive_combinatorics_sieve_3 htA]
    refine CoefficientData.S_is (n := 1) _ fun i => ?_
    show (if iA ≤ i ∧ i < exponential_map_definition then 1 else 0) ≤ 1
    split_ifs <;> simp
  have h_bilinear_bound_4 : g.consistent_weighting (g.interval_indicator_sum iA exponential_map_definition) := by rw [← g.eq_additive_combinatorics_sieve_3 htA]; exact CoefficientData.evaluation_bound_under_condition _
  have h_single_le_sum : ∀ m μ, g.interval_indicator_sum iA exponential_map_definition m μ ≤ 1 := by rw [← g.eq_additive_combinatorics_sieve_3 htA]; exact CoefficientData.S_bounded_by_one _
  have h_beta_bound_10 : 10 * g.β ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ≤ (g.β * T) ^ c := by simpa using h_homogeneous_2 hc1
    calc 10 * g.β = g.β * 10 := by ring
      _ ≤ g.β * T := mul_le_mul_of_nonneg_left (by linarith only [h_sc_lower_bound]) beta_ne_zero.le
      _ ≤ (g.β * T) ^ c := h1
  have ten_le_t_pow_c : (10 : ℝ) ≤ T ^ c := by
    have h1 : T ≤ T ^ c := by simpa using t_pow_le_truncation hc1
    linarith only [h1, h_sc_lower_bound]
  have h_bound_113 : 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := by
    calc 10 * g.β * sc.Y = sc.Y * (10 * g.β) := by ring
      _ ≤ sc.Y * (g.β * T) ^ c := mul_le_mul_of_nonneg_left h_beta_bound_10 (by positivity)
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' := h_scale_bound_3
  have h_bounding_fn_eq : (bounding_function_computation_height_and_lattice_definitions : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := by rw [h_coeff_bounded]; push_cast; ring
  have bounding_function_height : 10 * g.β * sc.Y ≤ bounding_function_computation_height_and_lattice_definitions := by
    rw [h_bounding_fn_eq]
    have hb1 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ b := one_le_pow₀ h_q0_ge_one
    calc 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := h_bound_113
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := le_mul_of_one_le_right (by positivity) hb1
  set e' : ℝ := 120 * extract_a_component_from_tuple with coroot_commutes_with_other_e
  set G' : ℝ := 10 ^ 6 * T ^ 20 * automorphic_function_with_character with hG'
  have h_t_le_sq : T ≤ T ^ 20 := by simpa using t_pow_le_truncation (show 1 ≤ 20 by norm_num)
  have named_assignment : T ^ 20 ≤ G' := by
    have h1 : (1 : ℝ) ≤ 10 ^ 6 * automorphic_function_with_character := by
      calc (1 : ℝ) ≤ automorphic_function_with_character := h_one_le_g
        _ ≤ 10 ^ 6 * automorphic_function_with_character := le_mul_of_one_le_left (by linarith only [h_one_le_g]) (by norm_num)
    calc T ^ 20 = T ^ 20 * 1 := (mul_one _).symm
      _ ≤ T ^ 20 * (10 ^ 6 * automorphic_function_with_character) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = G' := by rw [hG']; ring
  have first_component : 120 * T ^ 20 ≤ T ^ m := by
    have h1 : T ^ 22 ≤ T ^ m := t_pow_le_truncation (by omega)
    have h2 : (120 : ℝ) ≤ T ^ 2 := by nlinarith only [h_sc_lower_bound]
    calc 120 * T ^ 20 ≤ T ^ 2 * T ^ 20 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = T ^ 22 := by ring
      _ ≤ T ^ m := h1
  have h_inv_t_le_one : e' ≤ 1 / T ^ 20 := by
    rw [coroot_commutes_with_other_e, h_approx_main, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [first_component]
  have hτ' : g.β⁻¹ ≤ (e' / T ^ 20) ^ 4 := by
    have h : T ^ (4 * (m + 20)) ≤ g.β := h_remaining_29 (h_first_component (by omega))
    have h4 : (extract_a_component_from_tuple / T ^ 20) ^ 4 = (T ^ (4 * (m + 20)))⁻¹ := by rw [h_approx_main]; field_simp; ring
    calc g.β⁻¹ ≤ (T ^ (4 * (m + 20)))⁻¹ := inv_anti₀ (by positivity) h
      _ = (extract_a_component_from_tuple / T ^ 20) ^ 4 := h4.symm
      _ ≤ (e' / T ^ 20) ^ 4 := by
          gcongr
          rw [coroot_commutes_with_other_e]; linarith only [chain_edge_pos]
  have h_lambda_nonneg_2 : (G' / e') ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_power_bound_29
    apply pow_le_pow_left₀ (by positivity)
    rw [hG', coroot_commutes_with_other_e, h_approx_main, div_le_iff₀ (by positivity)]
    have h1 : (10 : ℝ) ^ 6 ≤ 120 * T ^ 2 := by nlinarith only [h_sc_lower_bound]
    calc 10 ^ 6 * T ^ 20 * automorphic_function_with_character ≤ 120 * T ^ 2 * T ^ 20 * automorphic_function_with_character := by gcongr
      _ = T ^ 22 * (automorphic_function_with_character * T ^ m) * (120 * (T ^ m)⁻¹) := by
          field_simp
  exact ⟨h_sc_lower_bound, analytic_approx, valuation_subring_integral, beta_ne_zero, hce, hc1, obtain_pair_3, h_first_component, unitary_inverse_product, unitary_property, one_le_exp_beta, hX1, mul_support_subset, h_unitary_cond, t_pow_le_truncation, h_homogeneous_2, h_remaining_29, h_lo_bounded,
    sc_t_lower_bound, log_beta_bound, he0, subordinate_pair, hm1, h_product_lower_bound_2, isderm_implies_homogeneity, chain_edge_pos, hTm, hee, h_sum_bound_delta_pow, h_one_le_g, h_pow_lt_one, h_r_bound_le_qy, norm_eq_self_2, q_zero_pow_k, h_q0_ge_one, h_hgq, h_rho_pos_2,
    h_trans, h_strict_witness, h_rho_bound_8, implies_chain_step, h_det_norm_lower_bound, h_exact_bound, hTY, h_log_lower_bound_9, sc_mul_gk_le_s, h_one_mul, beta_pow_bound_2, h_pow_le_pow_11, h_chain_le, h_bound_34, h_mult_eq_one, two_t_le_t_sq, h_power_bound_29,
    h_div_inv, h_cont_within, h_order_cond, h_chain_link, h_ideal_approx, h_approximation_bound_2, h_bilinear_bound_4, h_single_le_sum, h_beta_bound_10, ten_le_t_pow_c, h_bound_113, h_bounding_fn_eq, bounding_function_height, h_t_le_sq, named_assignment,
    first_component, h_inv_t_le_one, hτ', h_lambda_nonneg_2⟩

end additive_combinatorics_sieve
