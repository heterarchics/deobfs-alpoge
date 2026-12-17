module

public import Proofs.diagonal_height_counting
public import Proofs.scaled_coeff_approx
public import Proofs.complex_inequality_bounds
public import Proofs.sieve_quality_invariants
public import Proofs.parametric_polynomial_bounds
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

private theorem power_bound_k_le_T61 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (h_k_exists_2 : (k : ℝ) < T ^ 60 + 1) : (k : ℝ) ≤ T ^ 61 := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have h_q_pow_le_t_2 : T ^ 61 = T ^ 60 * T := by ring
  have h_div_le_self : 1 ≤ T ^ 60 := one_le_pow₀ analytic_approx_3
  nlinarith

private theorem rho_le_q_from_shrinkage {T q ρ : ℝ} (hT : 0 < T) (hq : 0 ≤ q) (hρ : ρ ≤ q * (1 - 1 / T)) : ρ ≤ q := by
  have h0 : 0 ≤ 1 / T := by positivity
  nlinarith

private theorem monotone_product_bound {n L Y T : ℝ} (hn : 0 ≤ n) (hL : L ≤ Y) (hY : n * Y ≤ T) : n * L ≤ T :=
  le_trans (mul_le_mul_of_nonneg_left hL hn) hY

private theorem beta_times_T_exceeds_one {β T : ℝ} (hβ : 1 ≤ β) (hT : 100 ≤ T) : 1 < β * T := by
  nlinarith

private theorem T61_plus_lower_order_le_T62 {T : ℝ} (hT : 100 ≤ T) : T ^ 61 + 2 + T ≤ T ^ 62 := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ≤ T ^ 61 := le_self_pow₀ analytic_approx_3 (by norm_num)
  have a2 : T ^ 62 = T ^ 61 * T := by ring
  have a3 : 1 ≤ T ^ 61 := one_le_pow₀ analytic_approx_3
  nlinarith

private theorem ratio_bound_2hi_over_k {T β hi : ℝ} {k : ℕ} (hT : 100 ≤ T) (hβ : 0 < β) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ (k : ℝ)) : 2 * hi / k ≤ β / T ^ 2 := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_ker_finrank_eq : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  rw [div_le_div_iff₀ h_ker_finrank_eq (by positivity)]
  have h4 : 2 * T ^ 4 ≤ T ^ 60 := by
    have a1 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have a2 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ analytic_approx_3 (by norm_num))
    nlinarith [pow_pos valuation_subring_integral 4]
  have h5 : 2 * hi * T ^ 2 ≤ 2 * (β * T ^ 2) * T ^ 2 := by
    have := pow_pos valuation_subring_integral 2
    nlinarith
  have reduction_coordinate_height_dichotomy : 2 * (β * T ^ 2) * T ^ 2 = β * (2 * T ^ 4) := by ring
  have h7 : β * (2 * T ^ 4) ≤ β * k := mul_le_mul_of_nonneg_left (h4.trans hk) hβ.le
  linarith

private theorem ceiling_bound_le_three_beta_T_pow_six {T β matrix_entrywise_analytic_analytic_matrix_implicit_function : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (h_sup_nonneg : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (h_key_result_3 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ β * T ^ 2) :
    ((⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  push_cast
  have h1 : (⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * T ^ 4⌉₊ : ℝ) < 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * T ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * T ^ 4 ≤ 2 * (β * T ^ 2) * T ^ 4 := by
    have := pow_pos valuation_subring_integral 4
    nlinarith
  have h3 : (5 : ℝ) ≤ β * T ^ 6 := by
    have : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ analytic_approx_3 (by norm_num))
    nlinarith
  have h4 : 2 * (β * T ^ 2) * T ^ 4 = 2 * (β * T ^ 6) := by ring
  linarith

private theorem beta_T_sq_at_least_hundred {T β : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) : 100 ≤ β * T ^ 2 := by
  have h : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  nlinarith

private theorem nat_k_at_least_three {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : T ^ 60 ≤ (k : ℝ)) : 3 ≤ k := by
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have h3 : (3 : ℝ) ≤ k := le_trans (le_trans (by linarith) (le_self_pow₀ analytic_approx_3 (by norm_num))) hk
  exact_mod_cast h3

theorem main_variance_bound_additive_combinatorics_sieve_2 (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) {supported_by_K_only : ℕ} (supported_by_k_3 : 1 ≤ supported_by_K_only)
    (sieve_card_bound : parameter_constraints_main_result_estimates (2000 * (supported_by_K_only + 100)) sc g) (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T)
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, decreasing_truncated_sequence_prop sc.n (a α)) (h_main_implication_6 : ∀ α, g.consistent_weighting (a α))
    (imaginary_part_inequality : ∀ α m μ, a α m μ ≤ 1) {matrix_entrywise_analytic_analytic_matrix_implicit_function lo hi : ℝ} (h_bound_param : g.β ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function) (h_key_result_3 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ g.β * sc.T ^ 2)
    (term_sytkvn : g.β ≤ lo) (h_bound_66 : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (h_ratio_in_oval : hi / lo ≤ q₀ * (1 - 1 / sc.T))
    (hint : ∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ)
    (sieve_nonzero_cond : ∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      g.β / sc.T ^ 2 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
      matrix_entrywise_analytic_analytic_matrix_implicit_function * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ)
    {N : ℕ} [NeZero N] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
    (X : saturation_set → ZMod N) (T₀ : saturation_set → witt_vector_root_data) (T₁ : saturation_set → hp_decomp)
    (h_diff_in_ideal : (Fintype.card witt_vector_root_data : ℝ) ≤ Real.exp sc.T) (h_one_le_norm : (Fintype.card hp_decomp : ℝ) ≤ Real.exp sc.T)
    (h_norm_le_t : proper_analytic_action_data (fun ω => (X ω, T₀ ω, T₁ ω)))
    {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (algebraic_closure_Q_in_C β)] (U : ∀ β, saturation_set → ZMod (algebraic_closure_Q_in_C β))
    (hU : ∀ β, proper_analytic_action_data (U β)) (hU₀ : ∀ a, measurable_wrt (U (.inl a)) T₀) (hU₁ : ∀ b, measurable_wrt (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ (2000 * (supported_by_K_only + 100)) ≤ algebraic_closure_Q_in_C β ∧ (algebraic_closure_Q_in_C β : ℝ) ≤ Real.exp sc.T)
    (proper_action_exists : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → saturation_set → ZMod ((P : ℕ) ^ sc.n), proper_analytic_action_data (fun ω β => E β ω) ∧
      ∀ β, probability_x (fun ω => E β ω ≠ real_span_lie _ (inv_apply_2 (U β)) ω) ≤ sc.τ / 4)
    (h_witness_35 : (algebraic_closure_Q_in_C (.inr j) : ℝ) * sc.T ^ (2000 * (supported_by_K_only + 100)) ≤ N) (hN : (N : ℝ) ≤ Real.exp sc.T)
    {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (c : Fin k → ℤ) (hc : Function.Injective c)
    (h_basis_ext : ∀ v, 1 ≤ c v ∧ c v ≤ k + 2) (ul : ZMod (q₀ : ℕ) → ℤ)
    (hul : ∀ v, ((ul v : ℤ) : ZMod (q₀ : ℕ)) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + (q₀ : ℕ))
    (log_norm_sub_log_two : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ sc.T ^ 2) (h_bound_101 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ sc.T ^ 2)
    {w_threshold : ℝ} (neg_eps_mem : w_threshold = (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ)
    (injective_mod_p : sc.ω.weight_exception_sum_bound w_threshold fun P => Function.Injective fun v => (c v : ZMod (P : ℕ)))
    (D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k) (h_valuation_bound_5 : ∀ v, D.g v = foldr_update (c v)) (coproduct_pair_prop : ∀ v, D.R v = ⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4)
    (hfin : ∀ v, w.A.finite_step_range_condition (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ supported_by_K_only)
    (almost_every : ∀ v, sc.ω.weight_exception_sum_bound w_threshold fun P => ∀ E : Option (σ₀ ⊕ σ₁) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      valid_modular_assignment (sc.τ / 4) E (fun α => α.elim (inv_apply_2 X) fun β => inv_apply_2 (U β)) →
      dist (w.A.field_map P (D.z v)) (w.cone_module_from_family P sc.n (matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a)
        (update_add_multiple_additive_combinatorics_sieve E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹)
    {weighted_matrix_sum : ℕ} (h_fourth_component : weighted_matrix_sum = ⌈g.β / sc.T ^ 10⌉₊) (v : ZMod (q₀ : ℕ)) :
    integrated q₀ D.prime_power_vanishing v weighted_matrix_sum ≤ g.β ^ 2 * sc.T ^ 40 := by
  classical
  have mono_estimates := sieve_card_bound
  obtain ⟨⟨he, -⟩, -, exp_nilpotent_intertiner, h_bound_114, h_extracted, h_beta_lattice, hr_component, volume_real_thin_eq, -⟩ := sieve_card_bound
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith only [hT]
  have h_bound_54 : 100000 ≤ 2000 * (supported_by_K_only + 100) := by omega
  have h_pow_le_beta_2 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ analytic_approx_3 (by omega)) h_bound_114
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h_bound_114
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  have h_sup_nonneg : 0 < matrix_entrywise_analytic_analytic_matrix_implicit_function := lt_of_lt_of_le beta_ne_zero h_bound_param
  have h_lo_nonneg_2 : 0 < lo := lt_of_lt_of_le beta_ne_zero term_sytkvn
  have h_lower_bound_29 : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have h_k_exists_2 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have h_ceil_t_pow_bound : (k : ℝ) ≤ sc.T ^ 61 := power_bound_k_le_T61 hT h_k_exists_2
  have k_at_least_three : 3 ≤ k := nat_k_at_least_three hT h_lower_bound_29
  have h_k_pos : 0 < k := by omega
  have q_pos_3 : (0 : ℝ) < ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.pos
  have h_delta_bound_3 : 0 ≤ hi / lo := div_nonneg (by linarith) h_lo_nonneg_2.le
  have h_nonneg_product_10 : hi / lo ≤ sc.T := (rho_le_q_from_shrinkage valuation_subring_integral q_pos_3.le h_ratio_in_oval).trans hq₀
  have h_pos_algebraic_closure : (0 : ℝ) < algebraic_closure_Q_in_C (.inr j) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_local_bound_2 := polynomial_exponential_bounds.ratio_small_bound (T := sc.T) (e := sc.e) (τ := sc.τ) (algebraic_closure_Q_in_C := algebraic_closure_Q_in_C (.inr j)) (exists_le_A_k_R := N) (k := k)
    (q := ((q₀ : ℕ) : ℝ)) hT h_bound_54 sc.chain_edge_lengths_positive he sc.tau_le_bound_2 (by positivity) h_ceil_t_pow_bound q_pos_3.le hq₀ h_pos_algebraic_closure h_witness_35
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h_nonneg_ratio_2 : 0 ≤ ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * algebraic_closure_Q_in_C (.inr j) / N := by positivity
  have g_nonzero_tau : 0 ≤ sc.τ / 4 := by have := sc.tau_positive; positivity
  have tau_le_bound : sc.τ / 4 ≤ (sc.T ^ 900)⁻¹ := by linarith only [h_local_bound_2, h_nonneg_ratio_2]
  have h_bound_ratio_3 : ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * algebraic_closure_Q_in_C (.inr j) / N ≤ (sc.T ^ 900)⁻¹ := by linarith only [h_local_bound_2, g_nonzero_tau]
  obtain ⟨h_sum_bound_14, h_bound_11⟩ := polynomial_exponential_bounds.error_bound_expression_two_bounds (card := Fintype.card (Option (σ₀ ⊕ σ₁))) (k := k) hT h_pow_le_beta_2 h_ceil_t_pow_bound
    hcard (by positivity) le_rfl
  have lo_upper_bound : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := fun P hP => (sc.scaled_component_has P hP).1
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have h_card_bound_6 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
    have nonvanishing_log_representation : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith only [h_card_bound_6]) (sc.scaled_component_has P hP).2
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    exact monotone_product_bound quadratic_form_real_part_nonnegativity nonvanishing_log_representation sc.log_bound_13
  have h_product_ge_one : 1 < g.β * sc.T := beta_times_T_exceeds_one one_le_exp_beta hT
  have hK' : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left exp_nilpotent_intertiner beta_ne_zero.le
    have h2 : (g.β * sc.T) ^ 1 < (g.β * sc.T) ^ (2000 * (supported_by_K_only + 100)) := pow_lt_pow_right₀ h_product_ge_one (by omega)
    rw [pow_one] at h2
    linarith only [h1, h2, h_extracted]
  have power_bound_9 : sc.T ^ 62 ≤ (g.β * sc.T) ^ (2000 * (supported_by_K_only + 100)) := by
    have h1 : sc.T ^ 62 ≤ sc.T ^ (2000 * (supported_by_K_only + 100)) := pow_le_pow_right₀ analytic_approx_3 (by omega)
    have h2 : sc.T ^ (2000 * (supported_by_K_only + 100)) ≤ (g.β * sc.T) ^ (2000 * (supported_by_K_only + 100)) :=
      pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta) _
    linarith only [h1, h2]
  have h_integrable_10 : ∀ P ∈ sc.ω.S, k + 2 + (q₀ : ℕ) < (P : ℕ) := by
    intro P hP
    have hsum : ((k + 2 + (q₀ : ℕ) : ℕ) : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by
      rw [← hr_component]
      push_cast
      have h_lambda_shrink : sc.T ^ 61 + 2 + sc.T ≤ sc.T ^ 62 := T61_plus_lower_order_le_T62 hT
      linarith only [h_ceil_t_pow_bound, hq₀, h_lambda_shrink, power_bound_9, h_extracted]
    have h1 := (volume_real_thin_eq P hP).1
    have h2 : k + 2 + (q₀ : ℕ) ≤ ⌊sc.lo⌋₊ := by exact_mod_cast hsum
    omega
  set V : Option (σ₀ ⊕ σ₁) → saturation_set → ℤ := fun α => α.elim (inv_apply_2 X) fun β => inv_apply_2 (U β) with h_eval_3
  have h_det_unit : proper_analytic_action_data X := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_norm_le_t).1
  have indep_pair_prob : Indep X (pair_height_add T₀ T₁) := (indep_pair_iff_probabilistic_independence_bounds_3.mp h_norm_le_t).2.2
  have loc_instance_2 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact Loc.comp h_det_unit.1 (fun z : ZMod N => ((z.val : ℕ) : ℤ))
    | some β => exact Loc.comp (hU β).1 (fun z : ZMod (algebraic_closure_Q_in_C β) => ((z.val : ℕ) : ℤ))
  have v_bound : ∀ a, measurable_wrt (V (some (.inl a))) T₀ := by
    intro a ω ω' h
    show (((U (.inl a) ω).val : ℕ) : ℤ) = (((U (.inl a) ω').val : ℕ) : ℤ)
    rw [hU₀ a ω ω' h]
  have hV₁ : ∀ b, measurable_wrt (V (some (.inr b))) T₁ := by
    intro b ω ω' h
    show (((U (.inr b) ω).val : ℕ) : ℤ) = (((U (.inr b) ω').val : ℕ) : ℤ)
    rw [hU₁ b ω ω' h]
  have h_discrepancy_bound : ∀ v : ZMod (q₀ : ℕ), probability_x (fun ω => inv_apply_2 (coprimality_of_Z_up X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      inv_apply_2 X ω + ul v * V (some (.inr j)) ω) ≤ (sc.T ^ 900)⁻¹ := by
    intro v
    have hind : Indep X (fun ω => ul v * V (some (.inr j)) ω) :=
      indep_pair_prob.mono (independent_family_measure.Z_independent_of_itself X) (fun ω ω' h => by
        have h1 : T₁ ω = T₁ ω' := congrArg Prod.snd h
        show ul v * (((U (.inr j) ω).val : ℕ) : ℤ) = ul v * (((U (.inr j) ω').val : ℕ) : ℤ)
        rw [hU₁ j ω ω' h1])
    have hm : ∀ ω, |((ul v * V (some (.inr j)) ω : ℤ) : ℝ)| ≤
        ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * algebraic_closure_Q_in_C (.inr j) := by
      intro ω
      have hu1 := (hul v).2.1
      have hu2 := (hul v).2.2
      have complex_sign_to_zmod2 : (((U (.inr j) ω).val : ℕ) : ℝ) ≤ algebraic_closure_Q_in_C (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have unit_in_jacobson_radical_criterion : (0 : ℝ) ≤ (ul v : ℝ) := by
        have : (0 : ℤ) ≤ ul v := by omega
        exact_mod_cast this
      have h_ul_bound : (ul v : ℝ) ≤ (k : ℝ) + 2 + ((q₀ : ℕ) : ℝ) := by exact_mod_cast hu2
      show |((ul v * (((U (.inr j) ω).val : ℕ) : ℤ) : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_nonneg unit_in_jacobson_radical_criterion, abs_of_nonneg (by positivity)]
      exact mul_le_mul h_ul_bound complex_sign_to_zmod2 (by positivity) (by positivity)
    exact (entropy_decomposition_determinant.probabilistic_independence_bounds.exceptional_set_degree_bound h_det_unit hind hm).trans h_bound_ratio_3
  have h_col_ne_ul : ∀ v w', c w' ≠ ul v := by
    intro v w' h
    have := (h_basis_ext w').2
    have := (hul v).2.1
    omega
  have hε0 : 0 ≤ w_threshold := by
    rw [neg_eps_mem]
    have := sc.ω.h_lambda_positive
    positivity
  have hv' : ∀ v, sc.ω.weight_exception_sum_bound w_threshold fun P' => ∀ w', (c w' : ZMod (P' : ℕ)) ≠ (ul v : ZMod (P' : ℕ)) := by
    intro v
    unfold prime_weight_structure.weight_exception_sum_bound
    refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) hε0
    intro P hP
    simp only [Finset.mem_filter] at hP
    exfalso
    apply hP.2
    intro w' heq
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
    obtain ⟨witness_exists_4, h1b⟩ := h_basis_ext w'
    have h2 := (hul v).2.1
    have h3 := (hul v).2.2
    have hpos : 0 < ul v - c w' := by omega
    have hle := Int.le_of_dvd hpos heq
    have weight_lower_bound := h_integrable_10 P hP.1
    omega
  obtain ⟨h_lin_indep_5, scaled_coeff, h_log_bound_support⟩ := scaled_coefficient_properties (g := g) (n := sc.n) ha h_main_implication_6 imaginary_part_inequality h_sup_nonneg.le one_le_exp_beta hK'
  have h_b_le_approx : ∀ α m μ, ((matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) α m μ : ℝ) ≤ g.β * sc.T ^ 2 := fun α m μ => (scaled_coeff α m μ).trans h_key_result_3
  have transfer_prop_a : 2 * hi / k ≤ g.β / sc.T ^ 2 := ratio_bound_2hi_over_k hT beta_ne_zero hhi h_lower_bound_29
  obtain ⟨hint', h_min_gap, -⟩ := scaled_difference_bounds (n := sc.n) (i := none) (j := (some (Sum.inr j) : Option (σ₀ ⊕ σ₁))) (β := g.β) (T := sc.T)
    (poly_bounded_at := g.β * sc.T ^ 2) (k := k) h_sup_nonneg hhi h_k_pos transfer_prop_a hint sieve_nonzero_cond
  have hR₀ : ((⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * g.β * sc.T ^ 6 := ceiling_bound_le_three_beta_T_pow_six hT one_le_exp_beta h_sup_nonneg.le h_key_result_3
  have top_val_eq := polynomial_exponential_bounds.main_parametric_bound (c' := supported_by_K_only) (c := 2000 * (supported_by_K_only + 100)) (R₀ := ⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4) (k := k)
    hT (by omega) supported_by_k_3 h_bound_114 sc.chain_edge_lengths_positive he sc.t_upper_bound sc.scale_bound h_beta_lattice h_sup_nonneg.le h_key_result_3 h_ceil_t_pow_bound hR₀
  have hε : ((k : ℝ) + 2) * w_threshold ≤ 1 / 2 := by rw [neg_eps_mem]; exact top_val_eq.2.2.2
  have hR : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    intro v
    rw [coproduct_pair_prop v]
    exact le_add_of_nonneg_left (by positivity)
  have approx_bound : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤
      (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have homogeneous_approx_bound : 100 ≤ g.β * sc.T ^ 2 := beta_T_sq_at_least_hundred hT one_le_exp_beta
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 := by
    have h1 : (sc.T ^ 190)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx_3)
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ analytic_approx_3
    exact mul_le_mul_of_nonneg_left (h1.trans h2) beta_ne_zero.le
  have evasion_condition := extend_encoding_with_optional_branch (c := 2000 * (supported_by_K_only + 100)) (by omega) mono_estimates j h_norm_le_t hU₀ hU₁ hQb proper_action_exists h_witness_35
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have h_theta_le_bound : 1 / sc.T ≤ 1 := by rw [div_le_one valuation_subring_integral]; exact analytic_approx_3
  have log_bound_2 := main_counting_estimate_additive_combinatorics_sieve (w := w) (j := j) (b := matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • a) (V := V) (c := c) (D := D)
    (ω := sc.ω) (n := sc.n) (T := sc.T) (poly_bounded_at := g.β * sc.T ^ 2) (lo := lo) (hi := hi) (h_lo_nonneg := sc.lo)
    (τ := sc.τ / 4) (tau_val := (sc.T ^ 900)⁻¹) (ε := w_threshold) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R := (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ)) (B := (g.β * sc.T) ^ supported_by_K_only)
    (hT := hT) (hn := hn) (hcard := hcard) (hb := h_lin_indep_5) (homogeneous_approx_bound := homogeneous_approx_bound) (b_le_approximation := h_b_le_approx) (he₁ := he₁)
    (approx_bound := approx_bound) (hsupp := h_log_bound_support) (prime_lower_bound := lo_upper_bound) (hint := hint') (hk := k_at_least_three) (sieve_nonzero_cond := h_min_gap)
    (hlo := one_le_exp_beta.trans term_sytkvn) (hlh := h_bound_66) (hhi := hhi) (hV := loc_instance_2) (evasion_condition := evasion_condition) (hτ := g_nonzero_tau)
    (tau_le_bound := tau_le_bound) (h_bound_11 := h_bound_11) (hc := hc) (nonvanishing_log_representation := log_norm_sub_log_two) (injective_mod_p := injective_mod_p) (hg := h_valuation_bound_5) (hR := hR)
    (hfin := hfin) (hD := hD) (almost_every := almost_every) (hε := hε) (hΛ := top_val_eq.2.1) (X := X) (T₀ := T₀) (T₁ := T₁)
    (h_norm_le_t := h_norm_le_t) (hN := hN) (h_diff_in_ideal := h_diff_in_ideal) (h_one_le_norm := h_one_le_norm) (poly_inequality := rfl) (v_bound := v_bound) (hV₁ := hV₁) (P := q₀)
    (ul := ul) (hul := fun v => (hul v).1) (w_field := h_bound_101) (h_col_ne_ul := h_col_ne_ul) (hv' := hv') (h_discrepancy_bound := h_discrepancy_bound)
    (θ := 1 / sc.T) (hθ := hθ) (h_theta_le_bound := h_theta_le_bound) (h_ratio_in_oval := h_ratio_in_oval)
    (q := max weighted_matrix_sum (2 * ceiling_w_squared_T_squared (g.β * sc.T ^ 2) sc.T)) (hq := le_max_right _ _) (v := v)
  have witness_exists_2 := z_function_monotone q₀ D.prime_power_vanishing v (le_max_left weighted_matrix_sum (2 * ceiling_w_squared_T_squared (g.β * sc.T ^ 2) sc.T))
  refine le_trans witness_exists_2 (le_trans log_bound_2 ?_)
  rcases le_or_gt 0 (error_bound_expression_additive_combinatorics_sieve (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁))) k) with h0 | h0
  · exact rho_err_product_bound hT h_delta_bound_3 h_nonneg_product_10 h0 h_sum_bound_14
  · have h1 : 0 ≤ (1 + 1 / (1 / sc.T)) := by positivity
    have h2 : 0 ≤ 5 * (1 + hi / lo) := by positivity
    have h3 : (1 + 1 / (1 / sc.T)) * (5 * (1 + hi / lo) * error_bound_expression_additive_combinatorics_sieve (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
        (g.β * (sc.T ^ 190)⁻¹) (Fintype.card (Option (σ₀ ⊕ σ₁))) k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 (mul_nonpos_of_nonneg_of_nonpos h2 h0.le)
    have h4 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith only [h3, h4]

end additive_combinatorics_sieve
