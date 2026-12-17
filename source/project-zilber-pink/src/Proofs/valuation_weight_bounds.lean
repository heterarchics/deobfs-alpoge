module
public import Proofs.norm_coverage_condition
public import Proofs.galois_field_decomposition
public import Proofs.frobenius_ideal_structure
public import Proofs.truncation_approximation_existence
public import Proofs.valuation_weight_bounds_2
public import Proofs.consistent_weighting_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.valuation_weight_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

theorem monotone_in_n_of {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (h : n ≤ n') : decreasing_truncated_sequence_prop n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (le_trans h hm)⟩

theorem indicator_sum_over_finite_set (g : Parameters) (s : Finset ℕ) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i) :
    ∑ j ∈ s, (g.scaled_indicator j).indicator (1 : ℝ → ℝ≥0) μ = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj =>
      Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.disjoint_supports hj) h' hμ) _]
    simp [hi, Set.indicator_of_mem hμ]
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem
      (fun h' => Set.disjoint_left.mp (g.disjoint_supports (by rintro rfl; exact hi hj)) h' hμ) _

theorem galois_element_property (g : Parameters) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.consistent_weighting (g.interval_indicator_sum i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold Parameters.interval_indicator_sum
    split_ifs
    · rw [indicator_sum_over_finite_set g _ hμ, indicator_sum_over_finite_set g _ hμ']
    · rfl
  · unfold Parameters.interval_indicator_sum
    split_ifs
    · refine Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hμ j ?_) _
      exact lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 h
    · rfl

theorem mul_inv_power_le_inv {t a : ℝ} (ht : 1 ≤ t) {m k : ℕ} (h : a ≤ t ^ k) :
    a * (t ^ (m + k))⁻¹ ≤ (t ^ m)⁻¹ := by
  have main_approximation_existence_e7_padic_matrix_and_dense_action : 0 < t ^ k := pow_pos (by linarith) _
  have htm : 0 < t ^ m := pow_pos (by linarith) _
  rw [pow_add, mul_inv, ← mul_assoc, mul_comm a, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.mpr htm.le)
    (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ h main_approximation_existence_e7_padic_matrix_and_dense_action.le)

theorem tenth_power_bound {x T : ℝ} (hT : 1 ≤ T) (h : x ^ 10 ≤ T) : x ≤ T ∧ x ^ 2 ≤ T := by
  constructor
  · by_cases hx : x ≤ 1
    · linarith
    · exact le_trans (le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)) h
  · by_cases hx : x ^ 2 ≤ 1
    · linarith
    · have : x ^ 2 ≤ (x ^ 2) ^ 5 := le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)
      calc x ^ 2 ≤ (x ^ 2) ^ 5 := this
        _ = x ^ 10 := by ring
        _ ≤ T := h

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.valuation_weight_bounds

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_existence_theorem_2 (hH : uniform_nonempty_property L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ threshold_natural_2 : ℕ, c₂ ≤ threshold_natural_2 ∧ ∀ cF : ℕ, threshold_natural_2 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
    ∀ sc₂ : sieve_parameter_context, scaled_schedule_condition w sc sc₂ g c₂ cF →
      ∀ p ∈ Ps, ∃ K : field_data_structure_main_existence_theorem w c₂ cF sc₂ (increase_K_by_log_T g sc.T) sc.T σ p κ,
        K.iA = iA ∧ K.Γ = power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ∧
          K.bounded_family_condition (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA commuting_subalgebra_def S) := by
  obtain ⟨cH, h_card_mul_le, left_kernel_of_one_minus_eps⟩ := main_field_existence_main_existence_theorem hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨c₁, hc₁⟩ := left_kernel_of_one_minus_eps cF hcF
  obtain ⟨c₃, hc₃⟩ := valuation_weight_bounds.existence_large_lower_bound (L := L) cF
  refine ⟨max c₁ c₃, fun c hc w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s h sc₂ hI p hp => ?_⟩
  obtain ⟨sc₁, ⟨one_minus_omega_ne, one_mem_n, h_sieve_component, x0_lower_bound⟩, h_one_in_sup, fderiv_bound, h_aeval_invariance, h_last_bound, h_one_minus_nonzero, h_last_component_16, h_last_component_8, h_move_eq_2⟩ :=
    hc₁ c (le_of_max_le_left hc) w sc sc₂ g h.jacobian_u_bound_exp h.eta hI
  have depth_bound_hypothesis := hc₃ c (le_of_max_le_right hc) w sc g σ κ iA commuting_subalgebra_def S q X V Ps s h fun α => (J α 1).log_q_le_t
  obtain ⟨⟨h_mem_map, h2n, log_two_half, fin_succ_lt, h_ramsey_bound⟩, h2_applied, ⟨h_fderiv2_bound, interval_component, h_pair_bound⟩, h_two_g_le_iter, witness_5, sieve_card_bound⟩ := hI
  obtain ⟨h_coeff_product, h_prime_factor_2, h_divides_2, -⟩ := h.prime_count_in_range p hp
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_tendsto_3 : sc.T ≤ sc₂.T := by rw [h_ramsey_bound]; exact le_self_pow₀ analytic_approx_3 (by norm_num)
  have main_hypothesis_bundle_instance : (1 : ℝ) ≤ sc₂.T := le_trans analytic_approx_3 h_tendsto_3
  have t_ge_hundred : (100 : ℝ) ≤ sc₂.T := le_trans hT h_tendsto_3
  have k_eta_bound : Real.exp (g.K * g.η) ≤ sc.T := h.jacobian_u_bound_exp.2.1.2.1
  have h_beta_bound_3 : sc.T ^ c ≤ g.β := h.jacobian_u_bound_exp.2.1.2.2.1
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h_beta_bound_3
  have h_support_bound_6 : w.supported_by_K_only ^ 10 ≤ sc.T := h.jacobian_u_bound_exp.2.2.2
  obtain ⟨c_lt_length, weight_sq_le_t⟩ := valuation_weight_bounds.tenth_power_bound analytic_approx_3 h_support_bound_6
  have hP2 : 2 ≤ prime_ideal_degree p := (p.1.P).2.two_le
  have hP1 : (1 : ℝ) ≤ (prime_ideal_degree p : ℝ) := by exact_mod_cast le_trans (by norm_num) hP2
  have h_finrank_pos : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have moller_column_decomposition : 1 ≤ Fintype.card w.D := by rw [h_finrank_pos]; exact Module.finrank_pos
  have wronskian_vanishing_membership : (prime_ideal_degree p : ℝ) ≤ sc.T :=
    le_trans (le_self_pow₀ hP1 (by omega)) h_divides_2
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h_derivation_kernel : (Fintype.card w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card w.D)).le
    refine le_trans h_derivation_kernel (le_trans ?_ h_divides_2)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
  have l_prime_exists : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← h_finrank_pos]; exact h_moller_2
  have h_tower_bound_2 : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  set Q := prime_power_exponent p with hQ
  have h_q_plus_one_bound : 1 ≤ Q := one_le_pow₀ hP1
  have pair_second_component : Q ≤ sc.T := by
    refine le_trans (pow_le_pow_right₀ hP1 ?_) h_divides_2
    have := (absNorm_equals_prime_pow_degree p).2.2
    rw [← h_finrank_pos] at this
    exact le_trans (Nat.sub_le _ _) this
  have htop : ∀ α, threshold_index (increase_K_by_log_T g sc.T) (iA α) Q ≤ (increase_K_by_log_T g sc.T).K := by
    intro α
    have h_dim_extension : iA α ≤ g.K := le_trans (h.tiles α).1 (h.tiles α).2
    have hfl : ⌊Real.log Q / g.η⌋₊ ≤ ⌈Real.log sc.T / g.η⌉₊ :=
      le_trans (Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) pair_second_component) g.h_eta_pos_3.le)) (Nat.floor_le_ceil _)
    show iA α + ⌊Real.log Q / g.η⌋₊ - 1 ≤ g.K + ⌈Real.log sc.T / g.η⌉₊
    omega
  have h_gamma_bound_5 : ∀ α, decreasing_truncated_sequence_prop sc.n (auxiliary_nonneg_function (increase_K_by_log_T g sc.T) (iA α) Q) := fun α =>
    valuation_weight_bounds.monotone_in_n_of (sieve_step_bound (increase_K_by_log_T g sc.T) (iA α) h_q_plus_one_bound).2.1 sc.n_at_least_one
  have consistent_weighting_3 : ∀ α, (increase_K_by_log_T g sc.T).consistent_weighting (auxiliary_nonneg_function (increase_K_by_log_T g sc.T) (iA α) Q) := fun α =>
    valuation_weight_bounds.galois_element_property _ (htop α)
  have padic_val_bound : ∀ α, ∀ m μ, auxiliary_nonneg_function (increase_K_by_log_T g sc.T) (iA α) Q m μ ≤ 1 := fun α =>
    (sieve_step_bound (increase_K_by_log_T g sc.T) (iA α) h_q_plus_one_bound).2.2.1
  have h_one_le_mul_3 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta main_hypothesis_bundle_instance
  have hadm : ∀ N : ℕ, sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ N →
      sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N := by
    intro N hN
    rw [x0_lower_bound, one_mem_n, h_one_in_sup, Real.rpow_natCast] at hN
    rcases le_or_gt 0 (sc.Y ^ sc.n) with log_height_nonneg_2 | log_height_nonneg_2
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_one_le_mul_3 (by omega)) log_height_nonneg_2) hN
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg log_height_nonneg_2.le (pow_nonneg (by linarith) _))
        (Nat.cast_nonneg _)
  let U : w.uniform_bound_data sc₁ σ κ (fun α => auxiliary_nonneg_function (increase_K_by_log_T g sc.T) (iA α) Q) g.β cF :=
    { truncated_polynomial_derivative_eval := fun α N _ hN nonvanishing_log_representation => Classical.choose
        (h_move_eq_2 σ (auxiliary_nonneg_function (increase_K_by_log_T g sc.T) (iA α) Q) N (h_gamma_bound_5 α) (consistent_weighting_3 α) (padic_val_bound α) (hadm N hN)
          (by rw [← h_one_in_sup]; exact nonvanishing_log_representation)) }
  have he₂ : sc₂.e ≤ 1 / 100 := by
    rw [h2_applied, one_div]
    exact inv_anti₀ (by norm_num) (le_trans t_ge_hundred (le_self_pow₀ main_hypothesis_bundle_instance (by omega)))
  have h_height_degree_bounds : 0 ≤ sc₂.e := sc₂.chain_edge_lengths_positive.le
  have h_nonneg_expression : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have he : 3600 * (Fintype.card κ : ℝ) * sc₁.e ≤ sc₂.e := by
    rw [h_aeval_invariance, h2_applied]
    refine valuation_weight_bounds.mul_inv_power_le_inv main_hypothesis_bundle_instance ?_
    calc 3600 * (Fintype.card κ : ℝ) ≤ sc₂.T ^ 2 * sc₂.T := by
          have h_radical_pos : (3600 : ℝ) ≤ sc₂.T ^ 2 :=
            le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) t_ge_hundred 2)
          exact mul_le_mul h_radical_pos (le_trans h_tower_bound_2 h_tendsto_3) h_nonneg_expression (pow_nonneg (by linarith) 2)
      _ = sc₂.T ^ 3 := by ring
      _ ≤ sc₂.T ^ 10 := pow_le_pow_right₀ main_hypothesis_bundle_instance (by norm_num)
  have hε : (Fintype.card κ : ℝ) * sc₁.e + sc₂.e / 2 ≤ 1 / 10 := by
    have edge_weight_nonneg : 0 ≤ sc₁.e := sc₁.chain_edge_lengths_positive.le
    have : 0 ≤ (Fintype.card κ : ℝ) * sc₁.e := mul_nonneg h_nonneg_expression edge_weight_nonneg
    linarith
  have hG : (50 * w.supported_by_K_only * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2 * sc₁.G ≤ sc₂.G := by
    have h_min_spec : 0 ≤ sc₁.G := by linarith [sc₁.t_upper_bound, sc₁.sc_T_lower_bound]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h_min_spec) h_last_component_16
    have hc : 2500 * w.supported_by_K_only ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc₂.T := by
      calc 2500 * w.supported_by_K_only ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 2 * sc.T * sc.T ^ 4 := by
            have iterated_tower_bounds_3 : (2500 : ℝ) ≤ sc.T ^ 2 :=
              le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
            have e1 : 2500 * w.supported_by_K_only ^ 2 ≤ sc.T ^ 2 * sc.T :=
              mul_le_mul iterated_tower_bounds_3 weight_sq_le_t (sq_nonneg _) (pow_nonneg valuation_subring_integral.le 2)
            have e2 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 4 := pow_le_pow_left₀ h_nonneg_expression h_tower_bound_2 4
            exact mul_le_mul e1 e2 (pow_nonneg h_nonneg_expression 4) (mul_nonneg (pow_nonneg valuation_subring_integral.le 2) valuation_subring_integral.le)
        _ = sc.T ^ 7 := by ring
        _ ≤ sc.T ^ 30 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
        _ = sc₂.T := h_ramsey_bound.symm
    calc (50 * w.supported_by_K_only * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2
        = (2500 * w.supported_by_K_only ^ 2 * (Fintype.card κ : ℝ) ^ 4) * sc₂.T ^ 2 := by ring
      _ ≤ sc₂.T * sc₂.T ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = sc₂.T ^ 3 := by ring
  have ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₁.e * sc₁.T ^ 2 ≤ (sc₂.T ^ 5)⁻¹ := by
    rw [h_aeval_invariance, h_one_in_sup, show c₂ + 10 = 5 + (c₂ + 5) by omega]
    have h_min_spec : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T ^ (c₂ + 5) := by
      calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T * sc₂.T ^ 2 * sc₂.T ^ 2 := by
            have height_of_finite_family_nonneg : (0 : ℝ) ≤ sc₂.T := by linarith
            have h_finrank_bound_6 : (1000 : ℝ) ≤ sc₂.T :=
              le_trans (by norm_num) (le_trans (pow_le_pow_left₀ (by norm_num) hT 2)
                (by rw [h_ramsey_bound]; exact pow_le_pow_right₀ analytic_approx_3 (by norm_num)))
            have e1 : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 ≤ sc₂.T * sc₂.T ^ 2 :=
              mul_le_mul h_finrank_bound_6 (pow_le_pow_left₀ h_min_spec (le_trans l_prime_exists h_tendsto_3) 2) (pow_nonneg h_min_spec 2) height_of_finite_family_nonneg
            exact mul_le_mul e1 le_rfl (pow_nonneg height_of_finite_family_nonneg 2) (mul_nonneg height_of_finite_family_nonneg (pow_nonneg height_of_finite_family_nonneg 2))
        _ = sc₂.T ^ 5 := by ring
        _ ≤ sc₂.T ^ (c₂ + 5) := pow_le_pow_right₀ main_hypothesis_bundle_instance (by omega)
    calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ * sc₂.T ^ 2
        = (1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2) * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ := by ring
      _ ≤ (sc₂.T ^ 5)⁻¹ := valuation_weight_bounds.mul_inv_power_le_inv main_hypothesis_bundle_instance this
  have cone_satisfaction : U.good_function_structure_probabilistic_independence_bounds sc₂ (sc₂.T ^ 5)⁻¹ := by
    refine main_construction_data_additive_combinatorics_sieve.uniform_bound_data.lift_preserves_property_probabilistic_independence_bounds w U (main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.omega_is_valid (w := w) sieve_card_bound.2.2.1) ?_ (one_minus_omega_ne.trans h_mem_map.symm)
      (one_mem_n.trans h2n.symm) fderiv_bound (x0_lower_bound.trans fin_succ_lt.symm) (le_of_eq h_one_in_sup.symm) ?_ hε he h_last_component_8 ?_ hG
      (inv_le_one_of_one_le₀ (one_le_pow₀ main_hypothesis_bundle_instance)) ho
    · rw [h_one_in_sup]; exact le_trans c_lt_length h_tendsto_3
    · intro α; rw [h2n]; exact h_gamma_bound_5 α
    · exact le_trans (le_trans h_tower_bound_2 h_tendsto_3) (le_trans (by linarith) (Real.add_one_le_exp _))
  have hx1 : 1 < cubic_parameter g sc.T := by
    unfold cubic_parameter
    have lam_ge_hundred := mul_le_mul one_le_exp_beta hT (by norm_num) g.beta_pos_x.le
    have : (1 : ℝ) < g.β * sc.T := by linarith
    exact one_lt_pow₀ this (by norm_num)
  obtain ⟨h_power_bound_20, h_power_bound_9, -⟩ := power_bound_properties hP2 hx1
  have product_bound_pow : (prime_ideal_degree p : ℝ) ≤ g.β * sc.T := le_trans wronskian_vanishing_membership (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta)
  have h_c2_le_cf : c₂ ≤ cF := by omega
  have inv_log_sq_bound : sc.T⁻¹ ≤ (increase_K_by_log_T g sc.T).η := h.eta
  have log_height_bound_13 : (sc₂.n : ℝ) * Real.log sc₂.Y ≤ sc.T := by rw [h2n, fin_succ_lt]; exact sc.log_bound_13
  have h_exp_bound_2 : ∀ α, (increase_K_by_log_T g sc.T).β * Real.exp (iA α * (increase_K_by_log_T g sc.T).η) ≤
      (increase_K_by_log_T g sc.T).β * sc.T := fun α =>
    mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_trans (h.tiles α).1 (h.tiles α).2) g.h_eta_pos_3.le)) k_eta_bound) g.beta_pos_x.le
  have h_sc_ne_zero : sc₁.ω = sc₂.ω ∧ sc₁.n = sc₂.n ∧ sc₁.Y = sc₂.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ :=
    ⟨one_minus_omega_ne.trans h_mem_map.symm, one_mem_n.trans h2n.symm, x0_lower_bound.trans fin_succ_lt.symm, h_one_in_sup, fderiv_bound⟩
  refine ⟨⟨sieve_card_bound, h_c2_le_cf, h_ramsey_bound, hT, inv_log_sq_bound, h_support_bound_6, h_coeff_product, h_prime_factor_2, h_divides_2, h_tower_bound_2, log_height_bound_13, iA, htop, h_exp_bound_2, sc₁, h_sc_ne_zero,
    U, cone_satisfaction, power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T), ⟨_, rfl⟩, h_power_bound_20, ?_⟩, rfl, rfl, ?_, ?_⟩
  · refine le_trans h_power_bound_9.le ?_
    show (prime_ideal_degree p : ℝ) * (g.β * sc.T) ^ 3 ≤ (g.β * sc.T) ^ 4
    rw [pow_succ' (g.β * sc.T) 3]
    exact mul_le_mul_of_nonneg_right product_bound_pow (pow_nonneg (mul_nonneg g.beta_pos_x.le valuation_subring_integral.le) 3)
  · intro i
    have := valuation_weight_bounds.constructed_sequence_properties g sc.T σ sc.n sc.n_at_least_one κ Ps iA commuting_subalgebra_def S h.depth h.below i
    rw [h2n]; exact this
  · intro γ
    obtain ⟨h0, hY, nonvanishing_log_representation⟩ := depth_bound_hypothesis γ
    refine ⟨h0, ?_, nonvanishing_log_representation⟩
    show sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ _
    rw [x0_lower_bound, one_mem_n, h_one_in_sup, h_ramsey_bound]
    exact hY

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
