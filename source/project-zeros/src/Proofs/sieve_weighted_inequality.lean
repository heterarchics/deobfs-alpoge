module
public import Proofs.interval_indicator_sum
public import Proofs.parameter_refinement_existence
public import Proofs.equivariant_approximation_existence
public import Proofs.height_lower_bound
public import Proofs.product_dist_bound
public import Proofs.product_function_bounds
public import Proofs.sieve_constant_bounds
public import Proofs.additive_sieve_properties
public import Proofs.sieve_weighted_counting
public import Proofs.entropy_norm_bounds
public import Proofs.sieve_entropy_bounds_2
public import Proofs.sum_log_primes_bound

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem main_inequality_with_sieve_weights (hH : uniform_nonempty_property) (hC : main_approximation_property_field_galois_approximation) (hR : local_uniqueness_property) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc sc₁ : sieve_parameter_context) (g : Parameters),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → main_hypothesis_bundle_main_sieve_estimate c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (amf_construction : σ → flat_sequence g L) (iA exponential_map_definition : σ → ℕ), g.K ≤ 2 * L →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, L ≤ iA α ∧ iA α ≤ exponential_map_definition α ∧ exponential_map_definition α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < exponential_map_definition α → (amf_construction α).amf_construction i = 1) → (∀ α i, exponential_map_definition α ≤ i → (amf_construction α).amf_construction i = 0) →
      (∀ α, (amf_construction α).n ≤ sc.n) →
    ∀ (n' : σ → ℕ) (b k : ℕ) (z : ℝ), (∀ α, (amf_construction α).n ≤ n' α) → (∀ α, n' α + b ≤ k) →
      (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b → (∀ α, sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' α) →
      k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (bounding_function_computation_height_and_lattice_definitions : σ → ℕ) [∀ α, NeZero (bounding_function_computation_height_and_lattice_definitions α)] (rho_image_in_ball_2 : ℕ) [NeZero rho_image_in_ball_2],
      (∀ α, bounding_function_computation_height_and_lattice_definitions α = (q₀ : ℕ) ^ (n' α + b)) → rho_image_in_ball_2 = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ rho_image_in_ball_2 →
    ∀ (approx_condition : ∀ α, w.field_sieve_data sc₁ (bounding_function_computation_height_and_lattice_definitions α) (g.interval_indicator_sum (iA α) (exponential_map_definition α)))
      (JB : ∀ α, w.field_sieve_data sc rho_image_in_ball_2 ((amf_construction α).truncated_indicator_sum (iA α))) (R derivative_extension_analytic derivation_basis_derivation_wronskian_galois_invariance ε : ℝ),
      w.multi_sieve_quality approx_condition R derivative_extension_analytic ε → w.multi_sieve_quality JB R derivation_basis_derivation_wronskian_galois_invariance ε → 1 ≤ R → R ^ c ≤ g.β → derivative_extension_analytic ≤ sc.G → derivation_basis_derivation_wronskian_galois_invariance ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (minkowski_construction : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ minkowski_construction P) →
      (∀ P, 0 ≤ minkowski_construction P) →
      ∑ P ∈ Ps, Real.log P * ∑ α,
          ((g.interval_indicator_function (iA α) (exponential_map_definition α)).defect_term (g.β * Real.exp (exponential_map_definition α * g.η)) (s α P) P +
            ((amf_construction α).truncated_function_extension (iA α)).defect_term (g.β * Real.exp (iA α * g.η)) (s α P) P - s α P * Real.log P) ≤
        derivative_extension_analytic + derivation_basis_derivation_wronskian_galois_invariance + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
          (g.β / sc.T + 300 * ε * minkowski_construction P * Real.sqrt z + minkowski_construction P / sc.T) + Fintype.card σ * g.β := by
  obtain ⟨mod_Mprime_lift, operator_sum_decomp⟩ := hC
  obtain ⟨cN, hName⟩ := main_approximation_existence_additive_combinatorics_sieve_3 hH hR
  obtain ⟨nat_seq_to_real_seq, h_bounded_height⟩ := parameter_refinement_existence (mod_Mprime_lift + 1) (by omega)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = 200 * (mod_Mprime_lift + 3) * (mod_Mprime_lift + 3) := ⟨_, rfl⟩
  obtain ⟨c, h_upper_bound_9, h_nu_eval, h_nat_seq_bound, upper_bound_c⟩ : ∃ c : ℕ, c₀ ≤ c ∧ 20 * mod_Mprime_lift + 20 ≤ c ∧ nat_seq_to_real_seq ≤ c ∧ cN ≤ c :=
    ⟨c₀ + nat_seq_to_real_seq + cN + 20 * mod_Mprime_lift + 20, by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY parameter_constraints_main q₀ hq₀ σ _ _ hσ L amf_construction iA exponential_map_definition hK hypothesis_ref h_compat h_locally_finite_type_3 h_f_ne_zero_2 val_3
    n' b k z hn' hk hb h_infinite_place_2 h_k_lt_z hypothesis_z bounding_function_computation_height_and_lattice_definitions _ rho_image_in_ball_2 _ h_coeff_bounded h_choose_property pow_mul_bound approx_condition JB R derivative_extension_analytic derivation_basis_derivation_wronskian_galois_invariance ε shift_span_pair_third theta_in_nonunits hR1 h_radius_bound hDA h_intro_var2 hε0 epsilon_minus_one_mem
    Ps hPs s minkowski_construction hs infl_s_le_iterate_2 field_val_2
  rcases isEmpty_or_nonempty σ with h_sigma_6 | sigma_nonzero
  ·
    have h_poly_coeff_nonneg := multi_sieve_quality.s_nonneg w shift_span_pair_third
    have hB0 := multi_sieve_quality.s_nonneg w theta_in_nonunits
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul, add_zero]
    linarith
  have h_is_integral_16 : nat_seq_to_real_seq ≤ c := by nlinarith
  have pow_le_house_pow : cN ≤ c := by nlinarith
  obtain ⟨sc', sc_snd, h_sc_bound_6, h_sc_bound, h'Y, h'T, h_sc_bound_5, h_obtain_6, obtain_extra, h'e, term_oudyyu, last_component_10, h_sieve_weight, h_last_component_42⟩ :=
    h_bounded_height sc g (main_hypothesis_bundle_main_sieve_estimate.mono h_is_integral_16 parameter_constraints_main)
  obtain ⟨scale_params, destructure_result, h_witness_40, h_last_component_38, h_decomposition_3, h_obtained_tuple_2, witness_tuple, h_tuple_3, h_extra_witness, h_obtained_2, term_qmympw, large_decomposition, term_uyappw, h_last_component_11⟩ :=
    h_bounded_height sc₁ g (main_hypothesis_bundle_main_sieve_estimate.mono h_is_integral_16 (main_hypothesis_bundle_main_sieve_estimate.property_invariant_under_params parameter_constraints_main hω hT he hτ hlo hY))
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith only [sc.sc_T_lower_bound]
  have valuation_bound_9 : (1 : ℝ) ≤ sc'.T := by rw [h'T]; exact one_le_pow₀ analytic_approx
  have one_le_t : (1 : ℝ) ≤ scale_params.T := by rw [h_obtained_tuple_2, hT]; exact one_le_pow₀ analytic_approx
  have hTT' : sc.T ≤ sc'.T := by rw [h'T]; exact le_self_pow₀ analytic_approx (by norm_num)
  have h_sc1_le_t : sc₁.T ≤ scale_params.T := by rw [h_obtained_tuple_2, hT]; exact le_self_pow₀ analytic_approx (by norm_num)
  have hee' : sc.e ≤ sc'.e := le_trans (le_mul_of_one_le_left sc.chain_edge_lengths_positive.le (one_le_pow₀ valuation_bound_9)) term_oudyyu
  have h_edge_weight_le : sc₁.e ≤ scale_params.e := le_trans (le_mul_of_one_le_left sc₁.chain_edge_lengths_positive.le (one_le_pow₀ one_le_t)) term_qmympw
  have hGG' : sc.G ≤ sc'.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc.sc_T_lower_bound, sc.t_upper_bound]) (one_le_pow₀ valuation_bound_9)) last_component_10
  have h_g_le_g : sc₁.G ≤ scale_params.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc₁.sc_T_lower_bound, sc₁.t_upper_bound]) (one_le_pow₀ one_le_t)) large_decomposition
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) parameter_constraints_main.2.2.2.1
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have log_height_nonneg : (0 : ℝ) ≤ sc.Y := by linarith only [sc.Y_lower_bound_seven]
  have norm_inv_two_complex_le_one : 2 ≤ c * (sc.n + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := by omega
  have h_pow_le_4 : ∀ x : ℝ, 0 ≤ x → 10 * x ≤ g.β⁻¹ * (x * (g.β * sc.T) ^ 2) := by
    intro x hx
    have corollary_Q : 0 < g.β := g.beta_pos_x
    have : g.β⁻¹ * (x * (g.β * sc.T) ^ 2) = x * (g.β * sc.T ^ 2) := by field_simp
    rw [this]
    have pow_le_self_2 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [sc.sc_T_lower_bound]
    have iterated_tower_bounds_2 : (10 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith only [one_le_exp_beta, pow_le_self_2]
    nlinarith only [hx, iterated_tower_bounds_2, mul_le_mul_of_nonneg_left iterated_tower_bounds_2 hx]
  have h_scale_bound_8 : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * rho_image_in_ball_2 := by
    rw [h'Y, h_sc_bound_6]
    calc 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ 2) := h_pow_le_4 _ (pow_nonneg log_height_nonneg _)
      _ ≤ g.β⁻¹ * rho_image_in_ball_2 := by
          gcongr
          exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t norm_inv_two_complex_le_one) (pow_nonneg log_height_nonneg _)) pow_mul_bound
      _ ≤ sc'.τ * rho_image_in_ball_2 := by gcongr
  have h_height_eq : ∀ α, (bounding_function_computation_height_and_lattice_definitions α : ℝ) = (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := fun α => by
    rw [h_coeff_bounded α]; push_cast; ring
  have bounding_function_height : ∀ α, sc.Y * (g.β * sc.T) ^ 2 ≤ bounding_function_computation_height_and_lattice_definitions α := fun α => by
    rw [h_height_eq α]
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ (c) := le_self_pow₀ beta_in_t (by omega)
    have h2 := le_trans h1 hb
    have h3 := h_infinite_place_2 α
    calc sc.Y * (g.β * sc.T) ^ 2 = (sc.Y * (g.β * sc.T)) * (g.β * sc.T) := by ring
      _ ≤ (sc.Y * (g.β * sc.T) ^ (c)) * (q₀ : ℝ) ^ b := by
          gcongr
      _ ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := by gcongr
  have h_height_lower_bound : ∀ α, 10 * scale_params.Y ^ scale_params.n ≤ scale_params.τ * bounding_function_computation_height_and_lattice_definitions α := fun α => by
    rw [h_decomposition_3, h_witness_40, h1, hY, pow_one]
    calc 10 * sc.Y ≤ g.β⁻¹ * (sc.Y * (g.β * sc.T) ^ 2) := h_pow_le_4 _ log_height_nonneg
      _ ≤ g.β⁻¹ * bounding_function_computation_height_and_lattice_definitions α := by gcongr; exact bounding_function_height α
      _ ≤ scale_params.τ * bounding_function_computation_height_and_lattice_definitions α := by gcongr
  have hA' : ∀ α, ∃ J' : w.field_sieve_data scale_params (bounding_function_computation_height_and_lattice_definitions α) (g.interval_indicator_sum (iA α) (exponential_map_definition α)), J'.Y = (approx_condition α).Y := fun α =>
    main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (approx_condition α) destructure_result h_witness_40 h_last_component_38 h_decomposition_3 h_sc1_le_t h_edge_weight_le h_g_le_g witness_tuple (h_height_lower_bound α)
  choose h_obtain_result h_det_in_set using hA'
  have hB' : ∀ α, ∃ J' : w.field_sieve_data sc' rho_image_in_ball_2 ((amf_construction α).truncated_indicator_sum (iA α)), J'.Y = (JB α).Y := fun α =>
    main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (JB α) sc_snd h_sc_bound_6 h_sc_bound h'Y hTT' hee' hGG' h_sc_bound_5 h_scale_bound_8
  choose h_approx_cond_4 hb_component using hB'
  have hSA : ∀ α, ∃ J' : w.field_sieve_data scale_params (bounding_function_computation_height_and_lattice_definitions α) (g.interval_indicator_function (iA α) (exponential_map_definition α)).iterative_join, J'.Y = (approx_condition α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.replace_function_preserves_Y w (h_obtain_result α) (g.eq_additive_combinatorics_sieve_3 (h_compat α).2.2).symm
    exact ⟨J', hJ'.trans (h_det_in_set α)⟩
  choose h_choice_11 witness_choice using hSA
  have hSB : ∀ α, ∃ J' : w.field_sieve_data sc' rho_image_in_ball_2 ((amf_construction α).truncated_function_extension (iA α)).iterative_join, J'.Y = (JB α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.replace_function_preserves_Y w (h_approx_cond_4 α)
      ((amf_construction α).t_eq_t (le_trans (h_compat α).2.1 (h_compat α).2.2)).symm
    exact ⟨J', hJ'.trans (hb_component α)⟩
  choose h_choice_witness hsb_witness using hSB
  set N : ℕ := ⌈sc'.T ^ mod_Mprime_lift⌉₊ with hN
  obtain ⟨E, -, -, hE, -⟩ := exists_power_r_divisors (σ × Fin N → ZMod rho_image_in_ball_2) ∅
  set good_point_analytic_differentiability : σ × Fin N → product_finite_type → ZMod rho_image_in_ball_2 := fun k ω => E ω k with hLc
  have h_proper_action_19 : uniform_random_variable fun ω k => good_point_analytic_differentiability k ω := hE
  set Ω : σ → ℕ := fun α => (q₀ : ℕ) ^ n' α with sym_implies
  haveI h_exists_poly : ∀ α, NeZero (rho_image_in_ball_2 / bounding_function_computation_height_and_lattice_definitions α) := fun α => ⟨(Nat.div_pos (by rw [h_coeff_bounded α, h_choose_property]; exact Nat.pow_le_pow_right q₀.2.pos (hk α))
    (NeZero.pos _)).ne'⟩
  set ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data w.A := mk_finite_support_element Ps (fun P => span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => (((good_point_analytic_differentiability k ω).val : ZMod (P : ℕ)), (good_point_analytic_differentiability k ω).val / Ω k.1, (0 : Fin 1)))) with hν
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith only [sc.sc_T_lower_bound]
  have h_witness_62 : 20 * mod_Mprime_lift + 1 ≤ c := by omega
  have h_decay_bound_11 : 20 * mod_Mprime_lift ≤ c * (sc.n + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have h_is_closed_t : sc'.T ^ mod_Mprime_lift ≤ (g.β * sc.T) ^ (c) := by
    rw [h'T, ← pow_mul]
    exact le_trans (pow_le_pow_left₀ h_t_pos_2.le (le_mul_of_one_le_left h_t_pos_2.le one_le_exp_beta) _)
      (pow_le_pow_right₀ beta_in_t (by omega))
  have h_r_bound_le_qy : (1 : ℝ) ≤ sc.Y := by linarith only [sc.Y_lower_bound_seven]
  have h_q0_ge_one : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hσ' : (Fintype.card σ : ℝ) ≤ sc'.T := le_trans hσ hTT'
  have hfB : ∀ α i, ((amf_construction α).truncated_function_extension (iA α)).f i ≤ sc'.n := by
    intro α i
    rw [h_sc_bound_6]
    simp only [flat_sequence.truncated_function_extension, flat_sequence.min_remainder]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((amf_construction α).anti (Nat.zero_le i)) (val_3 α))
    · exact Nat.zero_le _
  have h_equiv_structure_2 : ∀ α, ((amf_construction α).truncated_function_extension (iA α)).morphism_structure (g.β * Real.exp (iA α * g.η)) := by
    intro α i _ _ hf
    simp only [flat_sequence.truncated_function_extension] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (iA α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) g.h_eta_pos_4.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.beta_pos_x.le
    · exact absurd rfl hf
  have h_decay_bound_6 : ∀ _ : σ, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ mod_Mprime_lift ≤ rho_image_in_ball_2 := by
    intro _
    rw [h'Y, h_sc_bound_6, h'T]
    have hb20 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by norm_num)) (by positivity)
    have : (g.β * sc.T ^ 20) ^ mod_Mprime_lift ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) :=
      le_trans (pow_le_pow_left₀ (mul_pos g.beta_pos_x (by positivity)).le hb20 mod_Mprime_lift)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ beta_in_t h_decay_bound_11)
    exact le_trans (mul_le_mul_of_nonneg_left this (pow_nonneg log_height_nonneg _)) pow_mul_bound
  have h_hgq : ∀ _ : σ, Real.log rho_image_in_ball_2 ≤ z := by
    intro _; rw [h_choose_property]; push_cast; rw [Real.log_pow]; exact h_k_lt_z
  have norm_nonneg_z : 0 ≤ z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_q0_ge_one)) h_k_lt_z
  have hz_in_prime_comp : z ≤ sc'.T := le_trans hypothesis_z hTT'
  have h_smul_collinear : R ≤ sc'.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := h_radius_bound
      _ ≤ g.β * sc'.T := le_mul_of_one_le_right g.beta_pos_x.le valuation_bound_9
      _ ≤ (g.β * sc'.T) ^ (mod_Mprime_lift + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le one_le_exp_beta valuation_bound_9) (by omega)
      _ ≤ sc'.G := h_sieve_weight
  have h_wronskian_bound : derivation_basis_derivation_wronskian_galois_invariance ≤ sc'.G := le_trans h_intro_var2 hGG'
  have witt_map_in_graded_ideal : ∀ α, 1 ≤ Ω α := fun α => Nat.one_le_pow _ _ q₀.2.pos
  have h_omega_le_u : ∀ α, (Ω α : ℝ) = (q₀ : ℝ) ^ n' α := fun α => by simp [sym_implies]
  have hypothesis_var : ∀ α, sc'.T ^ mod_Mprime_lift ≤ Ω α := fun α => by
    rw [h_omega_le_u α]
    exact le_trans h_is_closed_t (le_trans (le_mul_of_one_le_left (by positivity) h_r_bound_le_qy) (h_infinite_place_2 α))
  have h_aeval_zero_3 : ∀ α, (Ω α : ℝ) * sc'.T ^ mod_Mprime_lift ≤ rho_image_in_ball_2 := fun α => by
    rw [h_omega_le_u α, h_choose_property]; push_cast
    calc (q₀ : ℝ) ^ n' α * sc'.T ^ mod_Mprime_lift ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left (le_trans h_is_closed_t hb) (by positivity)
      _ = (q₀ : ℝ) ^ (n' α + b) := by rw [pow_add]
      _ ≤ (q₀ : ℝ) ^ k := pow_le_pow_right₀ h_q0_ge_one (hk α)
  have boolean_weight_sum : ∀ P ∈ Ps, (P : ℝ) ≤ sc'.T := fun P hP => le_trans (hPs P hP) hTT'
  have hs' : ∀ α P, s α P = 0 ∨ g.β / sc'.T ≤ s α P ∧ s α P ≤ g.β * sc'.T := by
    intro α P
    rcases hs α P with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨le_trans (div_le_div_of_nonneg_left g.beta_pos_x.le h_t_pos_2 hTT') h1,
        le_trans h2 (mul_le_mul_of_nonneg_left hTT' g.beta_pos_x.le)⟩
  have h_meet_step : sc'.T ^ mod_Mprime_lift ≤ N := Nat.le_ceil _
  have h_norm_not_dvd : (N : ℝ) ≤ g.β := by
    have h1 : (N : ℝ) < sc'.T ^ mod_Mprime_lift + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ sc'.T ^ mod_Mprime_lift := one_le_pow₀ valuation_bound_9
    have h3 : sc'.T ^ mod_Mprime_lift * sc.T ≤ sc.T ^ (c) := by
      rw [h'T, ← pow_mul, ← pow_succ]; exact pow_le_pow_right₀ analytic_approx (by omega)
    have h4 : 2 * sc'.T ^ mod_Mprime_lift ≤ sc'.T ^ mod_Mprime_lift * sc.T := by nlinarith only [h2, sc.sc_T_lower_bound]
    linarith only [h1, h2, h3, h4, parameter_constraints_main.2.2.2.1]
  have h_log_nonneg_26 : ∀ _ : σ, Real.log ((1 : ℕ) : ℝ) ≤ z := fun _ => by simp [norm_nonneg_z]
  have h_dep : uniform_random_variable fun ω (k : σ × Fin N) => (good_point_analytic_differentiability k ω, (0 : Fin 1)) := by
    have := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map h_proper_action_19 (Equiv.piCongrRight fun _ : σ × Fin N => (Equiv.prodUnique (ZMod rho_image_in_ball_2) (Fin 1)).symm)
    exact this
  have h_eq_t : scale_params.T = sc'.T := by rw [h_obtained_tuple_2, h'T, hT]
  have hfA : ∀ α i, (g.interval_indicator_function (iA α) (exponential_map_definition α)).f i ≤ scale_params.n := by
    intro α i; rw [h_witness_40, h1]; simp only [Parameters.interval_indicator_function]; split_ifs <;> omega
  have h_equiv_structure : ∀ α, (g.interval_indicator_function (iA α) (exponential_map_definition α)).morphism_structure (g.β * Real.exp (exponential_map_definition α * g.η)) := by
    intro α i _ _ hf
    simp only [Parameters.interval_indicator_function] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (exponential_map_definition α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) g.h_eta_pos_4.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.beta_pos_x.le
    · exact absurd rfl hf
  have h_decay_bound_3 : ∀ α, scale_params.Y ^ scale_params.n * (g.β * scale_params.T) ^ mod_Mprime_lift ≤ bounding_function_computation_height_and_lattice_definitions α := by
    intro α
    rw [h_decomposition_3, h_witness_40, h1, hY, pow_one, h_eq_t, h_height_eq α]
    have hb20 : (g.β * sc'.T) ^ mod_Mprime_lift ≤ (g.β * sc.T) ^ (c) := by
      rw [h'T]
      have : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by norm_num)) (by positivity)
      exact le_trans (pow_le_pow_left₀ (mul_pos g.beta_pos_x (by positivity)).le this mod_Mprime_lift)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ beta_in_t (by omega))
    have frobenius_power_eq : sc.Y ≤ (q₀ : ℝ) ^ n' α :=
      le_trans (le_mul_of_one_le_right log_height_nonneg (one_le_pow₀ beta_in_t)) (h_infinite_place_2 α)
    exact mul_le_mul frobenius_power_eq (le_trans hb20 hb) (by positivity) (by positivity)
  have log_bounded_by_z : ∀ α, Real.log (bounding_function_computation_height_and_lattice_definitions α) ≤ z := by
    intro α
    rw [h_coeff_bounded α]; push_cast; rw [Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk α) (Real.log_nonneg h_q0_ge_one)) h_k_lt_z
  have r_le_g : R ≤ scale_params.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := h_radius_bound
      _ ≤ g.β * scale_params.T := le_mul_of_one_le_right g.beta_pos_x.le one_le_t
      _ ≤ (g.β * scale_params.T) ^ (mod_Mprime_lift + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le one_le_exp_beta one_le_t) (by omega)
      _ ≤ scale_params.G := term_uyappw
  have h_deriv_le_g : derivative_extension_analytic ≤ scale_params.G := le_trans (hG ▸ hDA) h_g_le_g
  have omega_bound : ∀ α, (Ω α : ℝ) * scale_params.T ^ mod_Mprime_lift ≤ bounding_function_computation_height_and_lattice_definitions α := fun α => by
    rw [h_omega_le_u α, h_height_eq α, h_eq_t]
    exact mul_le_mul_of_nonneg_left (le_trans h_is_closed_t hb) (by positivity)
  have hdvd : ∀ α, bounding_function_computation_height_and_lattice_definitions α ∣ rho_image_in_ball_2 := fun α => by rw [h_coeff_bounded α, h_choose_property]; exact pow_dvd_pow _ (hk α)
  have hmul : ∀ α, bounding_function_computation_height_and_lattice_definitions α * (rho_image_in_ball_2 / bounding_function_computation_height_and_lattice_definitions α) = rho_image_in_ball_2 := fun α => Nat.mul_div_cancel' (hdvd α)
  have log_place_lower_bound : ∀ α, Real.log ((rho_image_in_ball_2 / bounding_function_computation_height_and_lattice_definitions α : ℕ) : ℝ) ≤ z := fun α => by
    have h0 : (0 : ℝ) < ((rho_image_in_ball_2 / bounding_function_computation_height_and_lattice_definitions α : ℕ) : ℝ) := by exact_mod_cast NeZero.pos _
    refine le_trans (Real.log_le_log h0 (by exact_mod_cast Nat.div_le_self _ _)) (h_hgq α)
  have h_val_bound_6 : uniform_random_variable fun ω (k : σ × Fin N) => (zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (good_point_analytic_differentiability k) ω, zmod_quotient_mod (bounding_function_computation_height_and_lattice_definitions k.1) (rho_image_in_ball_2 / bounding_function_computation_height_and_lattice_definitions k.1) (good_point_analytic_differentiability k) ω) :=
    independence_crt_family (fun k => bounding_function_computation_height_and_lattice_definitions k.1) (fun k => rho_image_in_ball_2 / bounding_function_computation_height_and_lattice_definitions k.1) (fun k => hmul k.1) good_point_analytic_differentiability h_proper_action_19
  have h_dvd_bound : ∀ α, Ω α ∣ bounding_function_computation_height_and_lattice_definitions α := fun α => by rw [h_coeff_bounded α]; exact pow_dvd_pow _ (Nat.le_add_right _ _)
  obtain ⟨Y_function_t_eq_s_plus_one, mono_witness, h_t_eq_s_plus_one, h_mono_bound_3⟩ := operator_sum_decomp w sc' g (main_hypothesis_bundle_main_sieve_estimate.mono (by omega) h_last_component_42) σ hσ'
    (fun α => (amf_construction α).truncated_function_extension (iA α)) hfB (fun α => g.β * Real.exp (iA α * g.η)) h_equiv_structure_2
    (fun _ => rho_image_in_ball_2) z h_decay_bound_6 h_hgq hz_in_prime_comp h_choice_witness R derivation_basis_derivation_wronskian_galois_invariance ε (multi_sieve_quality.Y_invariant w hsb_witness theta_in_nonunits) hR1 h_smul_collinear
    h_wronskian_bound hε0 epsilon_minus_one_mem Ω witt_map_in_graded_ideal hypothesis_var (fun α => h_aeval_zero_3 α) Ps boolean_weight_sum s minkowski_construction hs' infl_s_le_iterate_2 field_val_2 N
    h_meet_step h_norm_not_dvd (fun _ => 1) h_log_nonneg_26 good_point_analytic_differentiability (fun _ _ => (0 : Fin 1)) h_dep ν rfl
    (fun P hP => mk_finite_support_n_at_prime _ hP)
  obtain ⟨y_coord, h_y_coord_2, h_coord_2, coord_condition⟩ := operator_sum_decomp w scale_params g (main_hypothesis_bundle_main_sieve_estimate.mono (by omega) h_last_component_11) σ (h_eq_t ▸ hσ')
    (fun α => g.interval_indicator_function (iA α) (exponential_map_definition α)) hfA (fun α => g.β * Real.exp (exponential_map_definition α * g.η)) h_equiv_structure
    bounding_function_computation_height_and_lattice_definitions z h_decay_bound_3 log_bounded_by_z (h_eq_t ▸ hz_in_prime_comp) h_choice_11 R derivative_extension_analytic ε (multi_sieve_quality.Y_invariant w witness_choice shift_span_pair_third) hR1 r_le_g
    h_deriv_le_g hε0 epsilon_minus_one_mem Ω witt_map_in_graded_ideal (h_eq_t ▸ hypothesis_var) omega_bound Ps (h_eq_t ▸ boolean_weight_sum) s minkowski_construction (h_eq_t ▸ hs') infl_s_le_iterate_2 field_val_2 N
    (h_eq_t ▸ h_meet_step) h_norm_not_dvd (fun α => rho_image_in_ball_2 / bounding_function_computation_height_and_lattice_definitions α) log_place_lower_bound
    (fun k => zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (good_point_analytic_differentiability k)) (fun k => zmod_quotient_mod (bounding_function_computation_height_and_lattice_definitions k.1) (rho_image_in_ball_2 / bounding_function_computation_height_and_lattice_definitions k.1) (good_point_analytic_differentiability k)) h_val_bound_6 ν rfl
    (fun P hP => by
      rw [mk_finite_support_n_at_prime _ hP]
      congr 2
      funext ceil_t_pow
      congr 1
      exact (crt_reduce_to_trivial_fin _ _ (hmul ceil_t_pow.1) (h_dvd_bound ceil_t_pow.1) (Nat.pos_of_ne_zero (by have := witt_map_in_graded_ideal ceil_t_pow.1; omega)) (good_point_analytic_differentiability ceil_t_pow)).symm)
  have h_pow_le_pow_39 : (g.β * sc.T) ^ cN ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ beta_in_t upper_bound_c
  have h_pow_bound_35 : ∀ b' : ℕ, (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b' → sc.T ^ cN ≤ (q₀ : ℝ) ^ b' := fun b' h =>
    le_trans (pow_le_pow_left₀ h_t_pos_2.le (le_mul_of_one_le_left h_t_pos_2.le one_le_exp_beta) cN) (le_trans h_pow_le_pow_39 h)
  replace h_pow_bound_35 := h_pow_bound_35 b hb
  have h_power_bound_21 : ∀ α, sc.Y * (g.β * sc.T) ^ cN ≤ (q₀ : ℝ) ^ n' α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left h_pow_le_pow_39 log_height_nonneg) (h_infinite_place_2 α)
  have h_ball_bound : sc.Y ^ sc.n * (g.β * sc.T) ^ (cN * (sc.n + 1)) ≤ rho_image_in_ball_2 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t (Nat.mul_le_mul_right _ upper_bound_c)) (pow_nonneg log_height_nonneg _))
      pow_mul_bound
  have mem_adjoin_inverse_eval := fun α => hName w sc sc₁ g h1 hω hT he hτ hG hlo hY (main_hypothesis_bundle_main_sieve_estimate.mono pow_le_house_pow parameter_constraints_main) q₀ hq₀ L (amf_construction α) (iA α)
    (exponential_map_definition α) hK hypothesis_ref (h_compat α).1 (h_compat α).2.1 (h_compat α).2.2 (h_locally_finite_type_3 α) (h_f_ne_zero_2 α) (val_3 α) (n' α) b k z (hn' α) (hk α)
    h_pow_bound_35 (h_power_bound_21 α) h_k_lt_z hypothesis_z (bounding_function_computation_height_and_lattice_definitions α) rho_image_in_ball_2 (h_coeff_bounded α) h_choose_property h_ball_bound (approx_condition α) (JB α)
  choose S hS using mem_adjoin_inverse_eval
  set r : ℝ≥0 := (⌈sc.T ^ 3⌉₊ : ℝ≥0) with hr
  set lam_phi_x_submodule : w.A.M.F := kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => (good_point_analytic_differentiability k ω).val / Ω k.1) with h_height_bound_17
  set yh : w.A.M.F := span_of_finset_pairwise Finset.univ (fun k : σ × Fin N => S k.1 (good_point_analytic_differentiability k)) ⊞₂ (2 * r) • lam_phi_x_submodule with hyh
  have h_sum_pow_bound : dist ((w.multi_sieve_apply (fun k : σ × Fin N => h_choice_11 k.1) (fun k => zmod_modular_reduction (bounding_function_computation_height_and_lattice_definitions k.1) (good_point_analytic_differentiability k)) ⊞₂ r • lam_phi_x_submodule) ⊞₂
      (w.multi_sieve_apply (fun k : σ × Fin N => h_choice_witness k.1) good_point_analytic_differentiability ⊞₂ r • lam_phi_x_submodule)) yh ≤
      (sc.T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) := by
    have key := product_dist_bound_additive_combinatorics_sieve w bounding_function_computation_height_and_lattice_definitions hdvd Ω (fun α => (approx_condition α).Y) (fun α => (JB α).Y) S
      (fun α X hX => ⟨(approx_condition α).fix X hX, (approx_condition α).mean X hX⟩) (fun α X hX => ⟨(JB α).fix X hX, (JB α).mean X hX⟩)
      (fun α X hX => ⟨(hS α).1.span_implies hX, (hS α).2.1 X hX⟩) r (ρ := (sc.T ^ 3)⁻¹)
      (fun α X hX => (hS α).2.2.2.2.2.2 X hX) good_point_analytic_differentiability h_proper_action_19
    simp only [main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, witness_choice, hsb_witness]
    exact key
  rw [h_eq_t] at h_y_coord_2 h_coord_2 coord_condition
  set δ : ℝ := (sc'.T)⁻¹ with hδ
  set R₁ : ℝ := ((N : ℝ) * R * sc'.T) ^ (mod_Mprime_lift + 2) with hR₁
  set B₁ : ℝ := r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2)) with hB₁
  have h_product_bound_9 : (1 : ℝ) ≤ N * R * sc'.T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ valuation_bound_9) h_meet_step) hR1) valuation_bound_9
  have pow_le_bound_3 : ((N : ℝ) * R * sc'.T) ^ mod_Mprime_lift ≤ R₁ := pow_le_pow_right₀ h_product_bound_9 (by omega)
  have r_one_le : 1 ≤ R₁ := one_le_pow₀ h_product_bound_9
  have h_delta_2 : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ valuation_bound_9
  have h_local_analytic_frac : Loc (fun ω (k : σ × Fin N) => (good_point_analytic_differentiability k ω).val / Ω k.1) :=
    h_proper_action_19.1.comp (fun v (k : σ × Fin N) => (v k).val / Ω k.1)
  have step_mean_zero_5 : lam_phi_x_submodule.step_mean = 0 := (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid h_local_analytic_frac)).1
  have phi_zero : (r • lam_phi_x_submodule).step_mean = 0 := by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, step_mean_zero_5, mul_zero]
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ valuation_bound_9) h_meet_step
  have hK1 : (1 : ℝ) ≤ Fintype.card σ * N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hN1
  have opaque_proposition_trivial_proof : (Fintype.card σ : ℝ) * N ≤ sc.T * N := mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg _)
  have special_repr_impl := additive_combinatorics_sieve.sieve_entropy_norm_bounds.entropy_bound_product_index good_point_analytic_differentiability h_proper_action_19 Ω (h_hgq sigma_nonzero.some)
  have hrR : (r : ℝ) = (⌈sc.T ^ 3⌉₊ : ℝ) := by rw [hr, NNReal.coe_natCast]
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hrR]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos h_t_pos_2 3)).ne'
  have norm_inv_two_real_le_one : (r : ℝ) ≤ 2 * sc.T ^ 3 := by
    rw [hrR]
    linarith only [Nat.ceil_lt_add_one (pow_pos h_t_pos_2 3).le, one_le_pow₀ (n := 3) analytic_approx]
  have hΦ : w.approximation_sequence (r • lam_phi_x_submodule) R₁ B₁ δ :=
    additive_combinatorics_sieve.sieve_entropy_norm_bounds.tower_approximation_bound w h_local_analytic_frac r special_repr_impl hK1 opaque_proposition_trivial_proof norm_nonneg_z hypothesis_z sc.sc_T_lower_bound hN1 hR1 h'T hδ hr1 norm_inv_two_real_le_one (by omega)
  have cardinality_bound_9 : ∀ k : σ × Fin N, uniform_random_variable (good_point_analytic_differentiability k) := fun k => (indep_pi_iff.mp h_proper_action_19).1 k
  have h_step_mean_zero_12 : yh.step_mean = 0 :=
    additive_combinatorics_sieve.sieve_entropy_norm_bounds.sum_preserves_vanishing_sieve_entropy_norm_bounds _ _ _ (fun k => (hS k.1).2.1 (good_point_analytic_differentiability k) (cardinality_bound_9 k)) step_mean_zero_5
  have h0 := height_lower_bound_inequality w ν (h_y_coord_2.mono pow_le_bound_3 le_rfl) (mono_witness.mono pow_le_bound_3 le_rfl) r_one_le coord_condition h_mono_bound_3
    h_coord_2 h_t_eq_s_plus_one phi_zero hΦ h_sum_pow_bound h_step_mean_zero_12 h_delta_2 hδ1
  have hs0 : ∀ α P, 0 ≤ s α P := fun α P => by
    rcases hs α P with h | ⟨h1, -⟩
    · exact h.ge
    · exact le_trans (div_nonneg g.beta_pos_x.le h_t_pos_2.le) h1
  have h_c_ge_41 : 41 ≤ c := by
    have h3 : 3 ≤ mod_Mprime_lift + 3 := by omega
    have : 1800 ≤ c₀ := by
      rw [hc₀]
      calc 1800 = 200 * 3 * 3 := by norm_num
        _ ≤ 200 * (mod_Mprime_lift + 3) * (mod_Mprime_lift + 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 h3) h3
    omega
  have h_power_le_omega : ∀ α, sc.T ^ 41 ≤ (Ω α : ℝ) := fun α => by
    rw [h_omega_le_u α]
    calc sc.T ^ 41 ≤ (g.β * sc.T) ^ 41 := pow_le_pow_left₀ h_t_pos_2.le (le_mul_of_one_le_left h_t_pos_2.le one_le_exp_beta) 41
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ beta_in_t h_c_ge_41
      _ ≤ sc.Y * (g.β * sc.T) ^ c := le_mul_of_one_le_left (by positivity) h_r_bound_le_qy
      _ ≤ _ := h_infinite_place_2 α
  obtain ⟨hprime, hsize⟩ := sieve_entropy_norm_bounds.sieve_weighted_counting_bound w Ω (fun α => dvd_trans (h_dvd_bound α) (hdvd α)) witt_map_in_graded_ideal
    sc.sc_T_lower_bound h_power_le_omega Ps hPs (h_hgq sigma_nonzero.some) hypothesis_z good_point_analytic_differentiability h_proper_action_19 S (fun α => (hS α).1) (fun α => (hS α).2.1)
    (fun α => (hS α).2.2.1) (fun α => (hS α).2.2.2.1) (fun α => (hS α).2.2.2.2.1)
    (fun α => (hS α).2.2.2.2.2.1) s minkowski_construction hs0 infl_s_le_iterate_2 field_val_2
  have h_norm_bound_20 : norm_from_origin yh.is_rat_of ≤ 10 * sc.T ^ 4 * (Fintype.card σ * N) :=
    additive_combinatorics_sieve.sieve_entropy_norm_bounds.norm_bound_of_sum_shifted (fun k : σ × Fin N => S k.1 (good_point_analytic_differentiability k)) lam_phi_x_submodule r (fun k => (hS k.1).2.2.1 (good_point_analytic_differentiability k) (cardinality_bound_9 k))
      (by rw [h_height_bound_17, norm_sq_W_eq_H h_local_analytic_frac]; exact special_repr_impl) (by simp [Fintype.card_prod]) hK1 norm_nonneg_z hypothesis_z sc.sc_T_lower_bound norm_inv_two_real_le_one h_step_mean_zero_12
  haveI := sigma_nonzero
  exact sieve_entropy_norm_bounds.main_sieve_inequality_sieve_entropy_norm_bounds sc.sc_T_lower_bound h'T h_meet_step (Nat.ceil_lt_add_one (by positivity)).le hR1 h_radius_bound parameter_constraints_main.2.2.2.1
    (hc₀ ▸ h_upper_bound_9) one_le_exp_beta (log_beta_le_T hc1 parameter_constraints_main) rfl h_eq_t hσ norm_nonneg_z hypothesis_z hε0 hr1 norm_inv_two_real_le_one hPs field_val_2 h0 hprime
    h_norm_bound_20 (sieve_entropy_norm_bounds.asymptotic_inequality_for_large_T sc.sc_T_lower_bound) (sieve_entropy_norm_bounds.sum_log_primes_le_two_T_sq analytic_approx hPs) hsize

end additive_combinatorics_sieve
