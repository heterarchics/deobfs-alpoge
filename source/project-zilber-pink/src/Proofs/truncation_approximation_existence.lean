module
public import Proofs.extended_index_valuation
public import Proofs.galois_field_decomposition
public import Proofs.field_sieve_construction
public import Proofs.projection_module_properties
public import Proofs.lipschitz_approximation_predicate
public import Proofs.scaling_parameter_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem truncation_preserves_approximation_main_existence_theorem {g : Parameters} {T : ℝ} {a : ℕ → ℝ → ℝ≥0} (h : g.consistent_weighting a) : (increase_K_by_log_T g T).consistent_weighting a := by
  obtain ⟨h1, h2⟩ := h
  have disjoint_spans_preserved : ∀ {i j : ℕ} {μ : ℝ}, j < i → μ ∈ g.scaled_indicator i → μ ∉ g.scaled_indicator j := by
    intro i j μ hji hi hj
    obtain ⟨hi1, -⟩ := hi
    obtain ⟨-, hj2⟩ := hj
    have hle : g.β * Real.exp (((j : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hji) g.h_eta_pos_3.le)) g.beta_pos_x.le
    linarith
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i (lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩
  by_cases h_dim_extension : i < g.K
  · exact h1 m i h_dim_extension μ hμ μ' hμ'
  · have z : ∀ ν ∈ g.scaled_indicator i, a m ν = 0 := fun ν hν => h2 m ν fun j hj => disjoint_spans_preserved (by omega) hν
    rw [z μ hμ, z μ' hμ']

set_option maxHeartbeats 800000 in
theorem main_field_existence_main_existence_theorem (hH : uniform_nonempty_property L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) :
    ∃ cH : ℕ, c₂ ≤ cH ∧ ∀ cF : ℕ, cH + 10 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc sc₂ : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g → sc.T⁻¹ ≤ g.η →
        scaled_schedule_condition w sc sc₂ g c₂ cF →
        ∃ sc₁ : sieve_parameter_context, (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) ∧ sc₁.T = sc₂.T ∧
          sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧ sc.e ≤ sc₁.e ∧ sc.G ≤ sc₁.G ∧
          sc₂.T ^ 3 * sc₁.G ≤ sc₂.G ∧ Real.log (sc₁.G / sc₁.e) ≤ sc₂.T ∧
          ∀ (scaled_ker_projection : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n a →
            (increase_K_by_log_T g sc.T).consistent_weighting a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ q →
            (Fintype.card w.D : ℝ) * Real.log q ≤ sc₂.T →
            ∃ J : w.field_sieve_data sc₁ scaled_ker_projection q a, ∀ X, proper_analytic_action_data X → w.approximation_sequence (J.Y X) (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := by
  obtain ⟨c, hc⟩ := hH (c₂ + 10)
  refine ⟨c + c₂, by omega, fun cF hcF => ⟨600 * (c + 2 * c₂ + 10) + 700, fun c' hc' w sc sc₂ g hR hη hI => ?_⟩⟩
  obtain ⟨⟨hω, hn, hlo, hY, iterated_tower_bounds_3⟩, -, ⟨-, term_jlgpbm, hi_component⟩, h_decomp_16, h_witness_from_hi, valuation_compat⟩ := hI
  obtain ⟨⟨⟨heR, -⟩, -, -, h_bound_114, term_sytkvn, h_beta_lattice, hr_component, volume_real_thin_eq, h_field_7⟩, -, h_remaining_14, supported_by_k_3⟩ := hR
  obtain ⟨⟨-, hK2, h_key, -, h_beta_sq_le_lo, -⟩, -⟩ := valuation_compat
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have t_le_pow_bound : sc.T ≤ sc₂.T := by rw [iterated_tower_bounds_3]; exact le_self_pow₀ analytic_approx_3 (by norm_num)
  have sc_t_lower_bound_2 : (100 : ℝ) ≤ sc₂.T := sc₂.sc_T_lower_bound
  have h_one_le_sc2 : (1 : ℝ) ≤ sc₂.T := by linarith
  have sc2_t_pos : (0 : ℝ) < sc₂.T := by linarith
  have h_pow_relation : ∀ k : ℕ, sc₂.T ^ k = sc.T ^ (30 * k) := fun k => by rw [iterated_tower_bounds_3, ← pow_mul]
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx_3).trans h_bound_114
  have one_lt_g_beta : (1 : ℝ) < g.β := (one_lt_pow₀ (by linarith) (by omega)).trans_le h_bound_114
  have beta_ne_zero : (0 : ℝ) < g.β := g.beta_pos_x
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx_3
  have h_one_le_product_3 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta h_one_le_sc2
  have h_beta_scale_gt_one : (1 : ℝ) < g.β * sc₂.T := one_lt_g_beta.trans_le (le_mul_of_one_le_right beta_ne_zero.le h_one_le_sc2)
  have h_pow_ineq : ∀ k : ℕ, (g.β * sc₂.T) ^ k ≤ (g.β * sc.T) ^ (30 * k) := fun k => by
    rw [pow_mul, iterated_tower_bounds_3]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by norm_num)) (by positivity)
  have h_min_spec : 0 ≤ sc.G := by linarith [sc.t_upper_bound]
  have he1 : sc.e ≤ (sc₂.T ^ (c₂ + 10))⁻¹ :=
    heR.trans (inv_anti₀ (by positivity) (by rw [h_pow_relation]; exact pow_le_pow_right₀ analytic_approx_3 (by omega)))
  have h_bound_69 : sc₂.T ≤ max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    le_max_of_le_right ((le_self_pow₀ h_one_le_sc2 (by omega)).trans (le_mul_of_one_le_left (by positivity) one_le_exp_beta))
  have dominating_seq_bound : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 / sc₂.T := by
    rw [one_div]; exact inv_anti₀ sc2_t_pos (le_self_pow₀ h_one_le_sc2 (by omega))
  have hτ_le : sc₂.τ ≤ ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 := by
    have h4 : ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 = (sc₂.T ^ (4 * c₂ + 44))⁻¹ := by
      field_simp; ring
    rw [h4]; exact hi_component
  have ratio_power_bound : (max sc.G (g.β * sc₂.T ^ (c + c₂)) / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G (g.β * sc₂.T ^ (c + c₂)) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have hb : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) ≤ (g.β * sc₂.T) ^ (c + 2 * c₂ + 10) := by
        have : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) = g.β * sc₂.T ^ (c + 2 * c₂ + 10) := by ring
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by omega)) (by positivity)
      calc (g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10)) ^ 20 ≤ ((g.β * sc₂.T) ^ (c + 2 * c₂ + 10)) ^ 20 :=
            pow_le_pow_left₀ (by positivity) hb 20
        _ ≤ ((g.β * sc.T) ^ (30 * (c + 2 * c₂ + 10))) ^ 20 := pow_le_pow_left₀ (by positivity) (h_pow_ineq _) 20
        _ = (g.β * sc.T) ^ (600 * (c + 2 * c₂ + 10)) := by rw [← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_product_ge_one (by omega)
        _ ≤ sc.ω.Λ := h_beta_lattice
    · rw [max_eq_left h]
      calc (sc.G / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ (sc.G / sc.e) ^ 20 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left h_min_spec sc.chain_edge_lengths_positive he1) 20
        _ ≤ sc.ω.Λ := sc.scale_bound
  obtain ⟨sc₁, one_minus_omega_ne, one_mem_n, h_sieve_component, x0_lower_bound, h_one_in_sup, fderiv_bound, h_aeval_invariance, h_one_minus_nonzero⟩ : ∃ sc₁ : sieve_parameter_context, sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧
      sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧
      sc₁.G = max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    ⟨{ ω := sc.ω, n := sc.n, T := sc₂.T, e := (sc₂.T ^ (c₂ + 10))⁻¹, τ := sc₂.τ,
       G := max sc.G (g.β * sc₂.T ^ (c + c₂)), lo := sc.lo, Y := sc.Y, scaled_component_has := sc.scaled_component_has,
       n_at_least_one := sc.n_at_least_one, log_bound_13 := sc.log_bound_13.trans t_le_pow_bound, sc_T_lower_bound := sc_t_lower_bound_2, t_upper_bound := h_bound_69,
       chain_edge_lengths_positive := by positivity, degree_bound_under_map_over_morphism := dominating_seq_bound, tau_positive := sc₂.tau_positive, tau_le_bound_2 := hτ_le, scale_bound := ratio_power_bound },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sc₁, ⟨one_minus_omega_ne, one_mem_n, h_sieve_component, x0_lower_bound⟩, h_one_in_sup, fderiv_bound, h_aeval_invariance, by rw [h_aeval_invariance]; exact he1, by rw [h_one_minus_nonzero]; exact le_max_left _ _,
    ?_, ?_, ?_⟩
  · rw [h_one_minus_nonzero, mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · calc sc₂.T ^ 3 * sc.G ≤ sc₂.T ^ 10 * sc.G :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_one_le_sc2 (by norm_num)) h_min_spec
        _ ≤ sc₂.G := h_decomp_16
    · calc sc₂.T ^ 3 * (g.β * sc₂.T ^ (c + c₂)) = g.β * sc₂.T ^ (c + c₂ + 3) := by ring
        _ ≤ g.β ^ cF * sc₂.T ^ cF :=
            mul_le_mul (le_self_pow₀ one_le_exp_beta (by omega)) (pow_le_pow_right₀ h_one_le_sc2 (by omega)) (by positivity)
              (by positivity)
        _ = (g.β * sc₂.T) ^ cF := (mul_pow _ _ _).symm
        _ ≤ sc₂.G := h_witness_from_hi
  · have := sieve_parameter_context.log_ratio_le_T sc₁
    rwa [h_one_in_sup] at this
  intro scaled_ker_projection a q _ ha h_main_implication_6 hle height_product_bound_height_invariance_and_dependence hq
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hc1 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ sc₂.T :=
    hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans (supported_by_k_3.trans t_le_pow_bound))
  have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_log_le_q : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have h_log_inverse_eq : Real.log q ≤ sc₂.T := le_trans (le_mul_of_one_le_left h_log_le_q moller_column_decomposition) hq
  have log_height_nonneg_2 : 0 ≤ sc.Y := by linarith [sieve_parameter_context.Y_lower_bound_seven sc]
  have hq' : (q : ℝ) ≤ Real.exp sc₁.T := by rw [h_one_in_sup]; exact (Real.log_le_iff_le_exp zero_character_bounded_denominator).1 h_log_inverse_eq
  have valuation_bound_2 : sc₁.Y ^ sc₁.n * ((increase_K_by_log_T g sc.T).β * sc₁.T) ^ c ≤ q := by
    rw [x0_lower_bound, one_mem_n, h_one_in_sup]
    show sc.Y ^ sc.n * (g.β * sc₂.T) ^ c ≤ q
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_one_le_product_3 (by omega)) (pow_nonneg log_height_nonneg_2 _)) height_product_bound_height_invariance_and_dependence
  have pow_two_le_c : sc₂.T ^ c ≤ sc.T ^ c' := by rw [h_pow_relation]; exact pow_le_pow_right₀ analytic_approx_3 (by omega)
  have hζ : (sc.T ^ c')⁻¹ ≤ (sc₂.T ^ c)⁻¹ := inv_anti₀ (by positivity) pow_two_le_c
  have hW : w.scaled_approximation_condition_field_sieve_construction c sc₁ (increase_K_by_log_T g sc.T) sc₁.T := by
    simp only [main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction, field_setup, h_one_in_sup, h_sieve_component, one_minus_omega_ne, x0_lower_bound]
    refine ⟨⟨hK2, h_key, pow_two_le_c.trans h_bound_114, (h_pow_ineq c).trans ((pow_le_pow_right₀ h_product_ge_one (by omega)).trans term_sytkvn),
      (h_pow_ineq c).trans ((pow_le_pow_right₀ h_product_ge_one (by omega)).trans h_beta_lattice), hr_component, ?_, h_field_7⟩,
      main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w hζ h_remaining_14, supported_by_k_3.trans t_le_pow_bound⟩
    intro P hP
    obtain ⟨h1, h2⟩ := volume_real_thin_eq P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  obtain ⟨ζ⟩ := hc w scaled_ker_projection sc₁ (increase_K_by_log_T g sc.T) hW a q (by rw [one_mem_n]; exact ha) h_main_implication_6 hle valuation_bound_2 hq'
  have he : (sc₁.T ^ (c₂ + 10))⁻¹ ≤ sc₁.e := le_of_eq (by rw [h_one_in_sup, h_aeval_invariance])
  have hτ : sc₁.τ ≤ (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹ := by
    rw [fderiv_bound, h_one_in_sup, show 4 * (c₂ + 10) + 4 = 4 * c₂ + 44 by ring]; exact hi_component
  have h_continuous_4 : sc₂.T ^ c ≤ g.β * sc₂.T ^ (c + c₂) :=
    (pow_le_pow_right₀ h_one_le_sc2 (by omega)).trans (le_mul_of_one_le_left (by positivity) one_le_exp_beta)
  obtain ⟨h_mono_result_2, h_zeta_ne_zero⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w ζ (R' := sc₁.G) (B' := sc₁.G) (e' := sc₁.e) (τ' := sc₁.τ)
    (ε' := sc₁.e) (by rw [h_one_in_sup, h_one_minus_nonzero]; exact le_max_of_le_right h_continuous_4)
    (by rw [h_one_in_sup, h_one_minus_nonzero]; exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h_one_le_sc2 (by omega)) beta_ne_zero.le)) he hτ he
  obtain ⟨choose_witness, root_in_integral_closure⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w ζ (R' := sc₂.T ^ (c + c₂)) (B' := g.β * sc₂.T ^ (c + c₂))
    (e' := sc₁.e) (τ' := (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹) (ε' := sc₁.e)
    (by rw [h_one_in_sup]; exact pow_le_pow_right₀ h_one_le_sc2 (by omega))
    (by rw [h_one_in_sup]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_one_le_sc2 (by omega)) beta_ne_zero.le) he le_rfl he
  have h_g_beta_t_bound : (g.β * sc₂.T) ^ c₂ ≤ sc.lo := by rw [← hlo]; exact h_beta_sq_le_lo
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc₁.lo := by
    intro m μ hμ
    obtain ⟨i, hi, h_is_integral_9⟩ : ∃ i < (increase_K_by_log_T g sc.T).K, μ ∈ (increase_K_by_log_T g sc.T).scaled_indicator i := by
      by_contra kernel_nonzero
      push_neg at kernel_nonzero
      exact hμ (h_main_implication_6.2 m μ kernel_nonzero)
    obtain ⟨h_mu_property_2, mu_existence⟩ := h_is_integral_9
    rw [h_sieve_component]
    refine ⟨?_, ?_⟩
    · have e1 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by have := g.h_eta_pos_3; positivity)
      calc (1 : ℝ) < g.β := one_lt_g_beta
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right beta_ne_zero.le e1
        _ < μ := h_mu_property_2
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := mu_existence
        _ ≤ g.β * sc₂.T := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hi) g.h_eta_pos_3.le)).trans h_key) beta_ne_zero.le
        _ < (g.β * sc₂.T) ^ c₂ := lt_self_pow₀ h_beta_scale_gt_one (by omega)
        _ ≤ sc.lo := h_g_beta_t_bound
  have apply_extension : 10 * (Fintype.card w.D : ℝ) * sc₁.Y ^ sc₁.n ≤ sc₁.τ * q := by
    rw [x0_lower_bound, one_mem_n, fderiv_bound]
    have eval_sum_result : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * sc₂.T) ^ (c + c₂) := by
      have h_beta_times_t_ge_ten : 10 ≤ g.β * sc₂.T := by
        have := le_mul_of_one_le_left sc2_t_pos.le one_le_exp_beta
        linarith
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * sc₂.T * g.β := by gcongr
        _ = 10 * (g.β * sc₂.T) := by ring
        _ ≤ (g.β * sc₂.T) * (g.β * sc₂.T) := mul_le_mul_of_nonneg_right h_beta_times_t_ge_ten (by positivity)
        _ = (g.β * sc₂.T) ^ 2 := by ring
        _ ≤ (g.β * sc₂.T) ^ (c + c₂) := pow_le_pow_right₀ h_one_le_product_3 (by omega)
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc₂.T) ^ (c + c₂) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc₂.T) ^ (c + c₂)) := by ring
      _ ≤ sc₂.τ * q := mul_le_mul term_jlgpbm height_product_bound_height_invariance_and_dependence (by positivity) sc₂.tau_positive.le
  refine ⟨{ toapproximation_structure_field_sieve_construction := h_mono_result_2, omega_is_valid := by rw [one_minus_omega_ne]; exact additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.omega_is_valid w h_remaining_14,
            iterative_join := by rw [one_mem_n]; exact ha, le_one := hle, supp := hsupp, «hat» := apply_extension,
            log_q_le_t := by rw [h_one_in_sup]; exact hq }, fun X hX => ?_⟩
  show w.approximation_sequence (h_mono_result_2.Y X) (sc₂.T ^ (c + c₂)) (g.β * sc₂.T ^ (c + c₂)) sc₁.e
  rw [h_zeta_ne_zero, ← root_in_integral_closure]
  exact choose_witness.approx X hX

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
