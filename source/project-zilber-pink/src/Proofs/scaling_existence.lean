module
public import Proofs.extended_index_valuation
public import Proofs.galois_sieve_construction_2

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

theorem scaling_existence_main_existence_theorem (c₂ cF : ℕ) (hc₂ : 1 ≤ c₂) : ∃ c₀ : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters),
    w.full_approximation_property_field_sieve_construction c₀ sc g → sc.T⁻¹ ≤ g.η → ∃ sc₂ : sieve_parameter_context, scaled_schedule_condition w sc sc₂ g c₂ cF := by
  obtain ⟨c, hc⟩ := galois_sieve_construction L (4 * c₂ + 54 + cF) 30 (by omega) (by norm_num)
  refine ⟨c, fun w sc g hR hη => ?_⟩
  obtain ⟨sc', hω, hn, hlo, hY, hT, hτ, term_kzinvj, div_mul_cancel_3, he, -, hG, hFG, hR'⟩ := hc w sc g hR
  have valuation_bound_12 : (1 : ℝ) ≤ sc'.T := by linarith [sc'.sc_T_lower_bound]
  have h_pow_pos_7 : 0 < sc'.T := by linarith
  have house_pow_le_pow_house : ∀ {a b : ℕ}, a ≤ b → sc'.T ^ a ≤ sc'.T ^ b := fun h => pow_le_pow_right₀ valuation_bound_12 h
  have hinv : ∀ {a b : ℕ}, a ≤ b → (sc'.T ^ b)⁻¹ ≤ (sc'.T ^ a)⁻¹ :=
    fun h => inv_anti₀ (by positivity) (house_pow_le_pow_house h)
  have h_pow_nonneg_3 : 0 ≤ sc'.G := by linarith [sc'.t_upper_bound]
  have h_mem_colon : sc'.T ^ (4 * c₂ + 54 + cF) ≤ g.β := hR'.2.1.2.2.1
  obtain ⟨⟨-, -, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩, h_height_bound_lin, supported_by_k_3⟩ :=
    main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction.property_downward_in_c w hR'.2 valuation_bound_12 (show c₂ ≤ 4 * c₂ + 54 + cF by omega)
  obtain ⟨-, ⟨hK, k_eta_bound, -⟩⟩ := hR.1
  let sc₂ : sieve_parameter_context :=
    { sc' with
      e := (sc'.T ^ c₂)⁻¹
      chain_edge_lengths_positive := by positivity
      degree_bound_under_map_over_morphism := by
        rw [one_div]
        simpa using hinv (a := 1) (b := c₂) hc₂
      tau_le_bound_2 := by
        calc sc'.τ ≤ (sc'.T ^ (4 * c₂ + 54 + cF))⁻¹ := div_mul_cancel_3
          _ ≤ (sc'.T ^ ((c₂ + 1) * 4))⁻¹ := hinv (by omega)
          _ = ((sc'.T ^ c₂)⁻¹ / sc'.T) ^ 4 := by
            rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
      scale_bound := by
        refine le_trans ?_ sc'.scale_bound
        refine pow_le_pow_left₀ (div_nonneg h_pow_nonneg_3 (by positivity)) ?_ 20
        exact div_le_div_of_nonneg_left h_pow_nonneg_3 sc'.chain_edge_lengths_positive (he ▸ hinv (by omega)) }
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_t_pos_2 : 0 < sc.T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_log_nonneg_29 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx_3
  have h_log_abs_norm : Real.log sc.T ≤ sc.T := (Real.log_le_sub_one_of_pos h_t_pos_2).trans (by linarith)
  have h_eta_pos := g.h_eta_pos_3
  have h_bound_107 := g.eta_bound_5
  have h_eta_2 : g.η⁻¹ ≤ sc.T := (inv_le_comm₀ h_t_pos_2 h_eta_pos).1 hη
  have hm1 : (⌈Real.log sc.T / g.η⌉₊ : ℝ) < Real.log sc.T / g.η + 1 :=
    Nat.ceil_lt_add_one (div_nonneg h_log_nonneg_29 h_eta_pos.le)
  have eval_homogeneous_division_equivalence : Real.log sc.T / g.η ≤ sc.T * sc.T := by
    rw [div_eq_mul_inv]
    exact mul_le_mul h_log_abs_norm h_eta_2 (inv_nonneg.2 h_eta_pos.le) h_t_pos_2.le
  have h_k_def_2 : ((increase_K_by_log_T g sc.T).K : ℝ) = (g.K : ℝ) + (⌈Real.log sc.T / g.η⌉₊ : ℝ) := by
    simp [increase_K_by_log_T]
  have t_le_l30 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  have h_alg_map_eq_2 : ((increase_K_by_log_T g sc.T).K : ℝ) ≤ sc'.T := by
    rw [h_k_def_2, hT]
    have : sc.T + sc.T * sc.T + 1 ≤ sc.T ^ 3 := by nlinarith
    linarith
  have h_exp_bound_10 : Real.exp ((increase_K_by_log_T g sc.T).K * (increase_K_by_log_T g sc.T).η) ≤ sc'.T := by
    have eta_bound : (increase_K_by_log_T g sc.T).η = g.η := rfl
    rw [h_k_def_2, eta_bound, hT, add_mul, Real.exp_add]
    have card_lower_bound : (⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η ≤ Real.log sc.T + g.η := by
      have := mul_le_mul_of_nonneg_right hm1.le h_eta_pos.le
      rwa [add_mul, div_mul_cancel₀ _ h_eta_pos.ne', one_mul] at this
    have hE : Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ 3 * sc.T := by
      calc Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ Real.exp (Real.log sc.T + g.η) :=
            Real.exp_le_exp.2 card_lower_bound
        _ = sc.T * Real.exp g.η := by rw [Real.exp_add, Real.exp_log h_t_pos_2]
        _ ≤ sc.T * 3 := by
            gcongr
            calc Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
              _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ = 3 * sc.T := by ring
    calc Real.exp (g.K * g.η) * Real.exp ((⌈Real.log sc.T / g.η⌉₊ : ℝ) * g.η) ≤ sc.T * (3 * sc.T) :=
          mul_le_mul k_eta_bound hE (Real.exp_pos _).le h_t_pos_2.le
      _ ≤ sc.T ^ 3 := by nlinarith
      _ ≤ sc.T ^ 30 := t_le_l30
  have h_witness_cover : field_setup c₂ sc₂ (increase_K_by_log_T g sc.T) sc₂.T := ⟨h_alg_map_eq_2, h_exp_bound_10, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩
  have h_min_spec : 0 ≤ sc.G := by linarith [sc.t_upper_bound]
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ valuation_bound_12).trans h_mem_colon
  have beta_in_t : 1 ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta valuation_bound_12
  refine ⟨sc₂, ⟨hω, hn, hlo, hY, hT⟩, rfl, ⟨hτ, term_kzinvj, div_mul_cancel_3.trans (hinv (by omega))⟩,
    (mul_le_mul_of_nonneg_right (house_pow_le_pow_house (by omega)) h_min_spec).trans hG,
    (pow_le_pow_right₀ beta_in_t (by omega)).trans hFG, ?_⟩
  exact ⟨⟨⟨le_rfl, term_kzinvj⟩, h_witness_cover⟩, h_witness_cover, h_height_bound_lin, supported_by_k_3⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
