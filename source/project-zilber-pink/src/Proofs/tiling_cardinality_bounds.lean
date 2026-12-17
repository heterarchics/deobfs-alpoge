module
public import Proofs.field_construction_data
public import Proofs.prime_cardinality_finrank_bound
public import Proofs.part_decomposition_variance
public import Proofs.projection_module_properties
public import Proofs.field_parameter_inequality_chain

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

namespace product_log_bounds

variable {w : main_construction_data_additive_combinatorics_sieve L} {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA commuting_subalgebra_def : κ → ℕ} {S : κ → CoefficientData g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, saturation_set → uniform_ball w.D (q α)} {V : ∀ α, saturation_set → Θ α} {Ps : Finset (transcendental_witness L)}
  {s : κ → transcendental_witness L → ℝ}

theorem theta_ratio_finset (h : tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s) :
    1 ≤ g.β ∧ (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only ∧ 100 ≤ w.supported_by_K_only ∧ w.supported_by_K_only ^ 10 ≤ sc.T := by
  obtain ⟨⟨⟨_, _⟩, hW⟩, det_bound⟩ := h.jacobian_u_bound_exp
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  exact ⟨(one_le_pow₀ analytic_approx_3).trans hW.2.2.1, w.card_D_le_bound, w.entropy_admissible.hundred, det_bound.2.2⟩

theorem cardinality_D_squared_bound (h : tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s) :
    (Fintype.card w.D : ℝ) ≤ sc.T ∧ (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ sc.T := by
  obtain ⟨_, tower_degree_lower_bound, h_log_lower_bound_2, field_descent_valuation_4⟩ := theta_ratio_finset h
  have complexification_tensor_lift_2 : (1 : ℝ) ≤ w.supported_by_K_only := by linarith
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  refine ⟨tower_degree_lower_bound.trans ((le_self_pow₀ complexification_tensor_lift_2 (by norm_num)).trans field_descent_valuation_4), ?_⟩
  have z_sub_x_ne_zero : (100 : ℝ) ≤ w.supported_by_K_only ^ 8 := h_log_lower_bound_2.trans (le_self_pow₀ complexification_tensor_lift_2 (by norm_num))
  have h2 : (Fintype.card w.D : ℝ) ^ 2 ≤ w.supported_by_K_only ^ 2 := pow_le_pow_left₀ moller_character_formula tower_degree_lower_bound 2
  calc (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ w.supported_by_K_only ^ 2 * w.supported_by_K_only ^ 8 :=
        mul_le_mul h2 z_sub_x_ne_zero (by norm_num) (by positivity)
    _ = w.supported_by_K_only ^ 10 := by ring
    _ ≤ sc.T := field_descent_valuation_4

theorem fiber_cardinality_bound_tiling_cardinality_bounds (h : tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s) :
    (Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  obtain ⟨_, tower_degree_lower_bound, h_log_lower_bound_2, field_descent_valuation_4⟩ := theta_ratio_finset h
  have hT : (10 : ℝ) ^ 20 ≤ sc.T := by
    have : (100 : ℝ) ^ 10 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_left₀ (by norm_num) h_log_lower_bound_2 10
    nlinarith
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [← w.card_D_eq_finrank]
    have l_pos : (0 : ℝ) ≤ w.supported_by_K_only := by linarith
    have hc : w.supported_by_K_only = (w.supported_by_K_only ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul l_pos]; norm_num
    calc (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := tower_degree_lower_bound
      _ = (w.supported_by_K_only ^ 10) ^ ((1 : ℝ) / 10) := hc
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) field_descent_valuation_4 (by norm_num)
  exact h.card_construction_leq_t_pow_four hT hd (field_parameter_inequality_chain.field_parameter_lower_bounds sc).2.2

end product_log_bounds

theorem main_inequality_from_hypothesis :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps, ∀ p (hp : p ∈ Ps), ∀ α : κ,
      (Fintype.card w.D : ℝ) * (scaled_power_times_base (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n : ℕ) ≤
          U.sc₂.τ * (extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ sc.n α) : ℕ) / 4 ∧
        (Fintype.card w.D : ℝ) * ((U.ctx p hp).Γ : ℕ) ≤ U.sc₂.τ * (q α : ℕ) / 4 := by
  intro c₂ cF _
  refine ⟨20, fun c hc w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s h U p hp α => ?_⟩
  obtain ⟨one_le_exp_beta, -, -, -⟩ := product_log_bounds.theta_ratio_finset h
  obtain ⟨h_moller_2, -⟩ := product_log_bounds.cardinality_D_squared_bound h
  obtain ⟨-, -, ⟨-, hτ, -⟩, -⟩ := U.inner
  set n := sc.n with hn
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have moller_character_formula : 0 ≤ d := Nat.cast_nonneg _
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have beta_ne_zero : 0 < g.β := g.beta_pos_x
  set B : ℝ := g.β * sc.T with hB
  have h_equivariant_perm : sc.T ≤ B := le_mul_of_one_le_left (by linarith) one_le_exp_beta
  have h_card_le_iterate : g.β ≤ B := le_mul_of_one_le_right beta_ne_zero.le (by linarith)
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have d_le_b : d ≤ B := h_moller_2.trans h_equivariant_perm
  have hP : ((prime_ideal_degree p : ℕ) : ℝ) ≤ sc.T := h.prime_norm_leq_threshold p hp
  have hP2 : 2 ≤ prime_ideal_degree p := (p.1.P).2.two_le
  have hx : 1 < cubic_parameter g sc.T := by
    show 1 < (g.β * sc.T) ^ 3
    exact one_lt_pow₀ (by linarith) (by norm_num)
  obtain ⟨scaled_denominator_result, h_valuation_lt_one_3, -⟩ := power_bound_properties hP2 hx
  set G := power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) with hG
  have wronskian_valuation_bounds : (1 : ℝ) ≤ G := hx.le.trans scaled_denominator_result
  have h_min_spec : (0 : ℝ) < G := by linarith
  have h_extra_10 : (G : ℝ) ≤ B ^ 4 := by
    have h3 : ((prime_ideal_degree p : ℕ) : ℝ) * cubic_parameter g sc.T ≤ B * B ^ 3 :=
      mul_le_mul (hP.trans h_equivariant_perm) le_rfl (by unfold cubic_parameter; positivity) hB0.le
    have : (B : ℝ) * B ^ 3 = B ^ 4 := by ring
    linarith
  have hY : (1 : ℝ) ≤ sc.Y ^ n := one_le_pow₀ (by linarith [(field_parameter_inequality_chain.field_parameter_lower_bounds sc).1])
  have hq : ∀ k : ℕ, k ≤ c * (n + 1) → B ^ k ≤ (q α : ℝ) := by
    intro k hk
    calc B ^ k ≤ B ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 hk
      _ ≤ sc.Y ^ n * B ^ (c * (n + 1)) := le_mul_of_one_le_left (by positivity) hY
      _ ≤ (q α : ℝ) := h.side α
  have derivation_valuation_transfer_from_hypotheses : 8 * n + 19 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) hc
    omega
  have d_eq_g : 4 * d * g.β ≤ 4 * B ^ 2 := by
    have := mul_le_mul d_le_b h_card_le_iterate beta_ne_zero.le hB0.le
    nlinarith
  have g_nonzero_tau : 0 ≤ U.sc₂.τ := (inv_nonneg.mpr beta_ne_zero.le).trans hτ
  refine ⟨?_, ?_⟩
  · have h_intro_44 : extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ sc.n α) =
        approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) sc.n := by
      have quadratic_form_real_part_nonnegativity : sc.n ≠ 0 := by have := sc.n_at_least_one; omega
      have hm : (sc.n - 1) % (2 * sc.n + 1) + 1 = sc.n := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [extended_index_from_prime, quadratic_form_real_part_nonnegativity, extended_index_modulus, hm]
    rw [h_intro_44]
    have hb := (approximation_error_bounds_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) sc.n).2
    simp only [scaled_power_cubed, Nat.cast_pow] at hb
    rw [← hG, ← hn] at hb
    set satisfies_system : ℝ := (approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) sc.n : ℝ) with h_satisfies_system
    have h1 : (G : ℝ) ^ (2 * n + 4) ≤ B ^ (8 * n + 16) := by
      calc (G : ℝ) ^ (2 * n + 4) ≤ (B ^ 4) ^ (2 * n + 4) := pow_le_pow_left₀ h_min_spec.le h_extra_10 _
        _ = B ^ (8 * n + 16) := by rw [← pow_mul]; ring_nf
    have h2 : (G : ℝ) ^ (2 * n + 3) ≤ B ^ (8 * n + 18) := by
      calc (G : ℝ) ^ (2 * n + 3) ≤ (G : ℝ) ^ (2 * n + 4) := pow_le_pow_right₀ wronskian_valuation_bounds (by omega)
        _ ≤ B ^ (8 * n + 16) := h1
        _ ≤ B ^ (8 * n + 18) := pow_le_pow_right₀ hB1 (by omega)
    have v_le_bound_expr : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) + (G : ℝ) ^ (2 * n + 3) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) ≤ 4 * B ^ 2 * B ^ (8 * n + 16) :=
        mul_le_mul d_eq_g h1 (by positivity) (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) + B ^ (8 * n + 18) ≤ B ^ (8 * n + 19) := by
        have : B ^ (8 * n + 19) = B * B ^ (8 * n + 18) := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) = 4 * B ^ (8 * n + 18) := by ring
        have : (0 : ℝ) ≤ B ^ (8 * n + 18) := by positivity
        nlinarith
      linarith [hq (8 * n + 19) derivation_valuation_transfer_from_hypotheses]
    have hsplit : (G : ℝ) ^ (n + 3) * (G : ℝ) ^ n = (G : ℝ) ^ (2 * n + 3) := by ring
    have h_system_satisfaction : 4 * d * g.β * (G : ℝ) ^ (n + 4) ≤ satisfies_system := by
      have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n ≤ satisfies_system * (G : ℝ) ^ n := by
        have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n = 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) := by ring
        linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hom : ((scaled_power_times_base (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n : ℕ) : ℝ) = (G : ℝ) ^ (n + 4) := by
      simp only [scaled_power_times_base, scaled_power_cubed, Nat.cast_mul, Nat.cast_pow]; rw [← hG, ← hn]; ring
    rw [hom]
    calc d * (G : ℝ) ^ (n + 4) = g.β⁻¹ * (d * g.β * (G : ℝ) ^ (n + 4)) := by field_simp
      _ ≤ U.sc₂.τ * (satisfies_system / 4) := mul_le_mul hτ (by linarith) (by positivity) g_nonzero_tau
      _ = U.sc₂.τ * satisfies_system / 4 := by ring
  · rw [U.gamma_power_bound p hp, ← hG]
    have v_le_bound_expr : 4 * d * g.β * (G : ℝ) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ≤ 4 * B ^ 2 * B ^ 4 := mul_le_mul d_eq_g h_extra_10 h_min_spec.le (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ 4 ≤ B ^ 7 := by
        have : B ^ 7 = B * B ^ 6 := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ 4 = 4 * B ^ 6 := by ring
        have : (0 : ℝ) ≤ B ^ 6 := by positivity
        nlinarith
      linarith [hq 7 (by omega)]
    calc d * (G : ℝ) = g.β⁻¹ * (d * g.β * (G : ℝ)) := by field_simp
      _ ≤ U.sc₂.τ * ((q α : ℝ) / 4) := mul_le_mul hτ (by linarith) (by positivity) g_nonzero_tau
      _ = U.sc₂.τ * (q α : ℝ) / 4 := by ring

theorem card_bound_by_t_pow_four :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps,
      (Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  have h4 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.sc_T_lower_bound; positivity
  linarith [product_log_bounds.fiber_cardinality_bound_tiling_cardinality_bounds h]

open Classical in
theorem instance_construction_for_bound :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps, letI := U.lv.h_lv_instance;
      p_adic_norm_formula (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA commuting_subalgebra_def S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  letI := U.lv.h_lv_instance
  obtain ⟨-, h_finrank_bound_4⟩ := product_log_bounds.cardinality_D_squared_bound h
  obtain ⟨⟨-, hn₂, -, h_map_im_eq, -⟩, -⟩ := U.inner
  have hX : proper_analytic_action_data (fun t γ => U.lv.doubly_stoch_matrix_field γ t) :=
    independent_family_measure.joint_valid_implies_component_valid (E := fun t γ => U.lv.doubly_stoch_matrix_field γ t) (E' := fun t α => V α t) U.lv.proper_action_data_2
  have hγ : ∀ γ, proper_analytic_action_data (U.lv.doubly_stoch_matrix_field γ) := (indep_pi_iff.mp hX).1
  rw [(iterative_sequence_structure.compatible_family_truncated_gauge_approximation.part_decomposition_and_variance_identity U.lv.Λ U.lv.doubly_stoch_matrix_field hX).2.2.2]
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  obtain ⟨-, h_extra_bound, -⟩ := field_parameter_inequality_chain.field_parameter_lower_bounds sc
  have h_triple_5 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := by positivity
  have hM : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 2 := by
    have e1 : (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ (sc.T / 100) * sc.T :=
      mul_le_mul (by linarith) sc.log_bound_13 h_triple_5 (by linarith)
    nlinarith
  calc ∑ γ, p_adic_norm_formula (U.lv.Λ.part γ (U.lv.doubly_stoch_matrix_field γ)) ^ 2 ≤ ∑ sum_over_gamma : extended_index_type_main_existence_theorem κ Ps sc.n, sc.T ^ 2 := by
        refine Finset.sum_le_sum fun γ _ => ?_
        have := U.lv.Λ.norm_sq_of_G_eq_j_times_v γ (U.lv.doubly_stoch_matrix_field γ) (hγ γ)
        rw [hn₂, h_map_im_eq] at this
        linarith
    _ = (Fintype.card (extended_index_type_main_existence_theorem κ Ps sc.n) : ℝ) * sc.T ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * sc.T ^ 2 := by
        have := product_log_bounds.fiber_cardinality_bound_tiling_cardinality_bounds h
        have : (0 : ℝ) ≤ sc.T ^ 2 := by positivity
        nlinarith
    _ ≤ sc.T ^ 6 := by
        have : (0 : ℝ) ≤ sc.T ^ 6 := by positivity
        nlinarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
