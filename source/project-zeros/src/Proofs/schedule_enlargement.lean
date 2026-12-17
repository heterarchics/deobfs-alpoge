module
public import Proofs.multidim_sieve_data
public import Proofs.parameter_refinement_bounds
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair

namespace monotone_sequence_condition_2

theorem property_upward_closed {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : decreasing_truncated_sequence_prop m a) (hmn : m ≤ n) : decreasing_truncated_sequence_prop n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

end monotone_sequence_condition_2

theorem existence_enlarged_schedule_for_large_c (hS : uniform_nonempty_property) (c' : ℕ) (hc' : 1 ≤ c') :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H →
    ∃ (sc₂ : sieve_parameter_context) (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (_ : ∀ α, w.field_sieve_data sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc.T ≤ sc₂.T ∧ sc.e ≤ sc₂.e ∧
      sc₂.G = sc.G ∧ sc₂.τ = sc.τ ∧ main_hypothesis_bundle_main_sieve_estimate c' sc₂ g ∧
      (∀ α, Real.exp (sc.T / 100) * sc.T ^ c ≤ Q₂ α) ∧ (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) ∧
      h_j_n_bound_condition e Q₂ (H * (g.β * sc.T) ^ c) 1 := by

  obtain ⟨ci, hci⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.parameter_refinement_inequalities.existence_of_refined_parameters hS c' 2 hc' le_rfl
  refine ⟨ci, ?_⟩
  intro c hc w sc g hR hG Pl h_pl_type σ _ _ _ _ e st m l L q₀ N Q _ _ H h_set_eq_singleton
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hR.2.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have hG' : (g.β * sc.T) ^ ci ≤ sc.G := (pow_le_pow_right₀ beta_in_t hc).trans hG
  obtain ⟨sc', hω, hn, hlo, hY, h_indep_family_2, -, hee, h_iso, hτ, parameter_constraints_main, -, -, h_move_eq_2⟩ := hci w sc g (main_hypothesis_bundle_main_sieve_estimate.mono hc hR) hG'
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈Real.exp (3 * sc.T / 2)⌉₊ := ⟨_, rfl⟩
  have hK1 : Real.exp (3 * sc.T / 2) ≤ K := hK ▸ Nat.le_ceil _
  have hK2 : (K : ℝ) < Real.exp (3 * sc.T / 2) + 1 := hK ▸ Nat.ceil_lt_add_one (Real.exp_pos _).le
  have abs_norm_pos_3 : 0 < K := by exact_mod_cast (Real.exp_pos _).trans_le hK1
  have h_log_height_nonneg_2 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have q_pos_3 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast h_log_height_nonneg_2 α
  have h_q_plus_one_bound : ∀ α, (1 : ℝ) ≤ Q α := fun α => by exact_mod_cast h_log_height_nonneg_2 α
  have prime_le_pb : ∀ α, (Q α : ℝ) ≤ Real.exp (sc.T / 100) := fun α => by
    rw [← Real.exp_log (q_pos_3 α)]
    exact Real.exp_le_exp.mpr (h_set_eq_singleton.log_q_bound_4 α)
  have h_continuous_3 : ∀ α, sc.T ^ c ≤ (Q α : ℝ) := fun α => by
    have h1 := h_set_eq_singleton.q_lower_bound α
    have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h3 : 0 ≤ sc.T ^ c := pow_nonneg (by linarith) _
    nlinarith
  have h_beta_sq_le_lo : ∀ α, Real.exp (3 * sc.T / 2) ≤ ((K * Q α : ℕ) : ℝ) := fun α => by
    push_cast
    calc Real.exp (3 * sc.T / 2) ≤ K := hK1
      _ = K * 1 := (mul_one _).symm
      _ ≤ K * Q α := mul_le_mul_of_nonneg_left (h_q_plus_one_bound α) (Nat.cast_nonneg _)
  have h_hi_sq_le : ∀ α, ((K * Q α : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := fun α => by
    push_cast
    have he1 : 1 ≤ Real.exp (3 * sc.T / 2) := Real.one_le_exp (by linarith)
    have e2_intertwining : 2 ≤ Real.exp (49 * sc.T / 100) := by
      have := Real.add_one_le_exp (49 * sc.T / 100)
      have := sc.sc_T_lower_bound
      linarith
    calc (K : ℝ) * Q α ≤ (Real.exp (3 * sc.T / 2) + 1) * Real.exp (sc.T / 100) :=
          mul_le_mul hK2.le (prime_le_pb α) (q_pos_3 α).le (by positivity)
      _ ≤ (2 * Real.exp (3 * sc.T / 2)) * Real.exp (sc.T / 100) := by gcongr; linarith
      _ = 2 * Real.exp (3 * sc.T / 2 + sc.T / 100) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (49 * sc.T / 100) * Real.exp (3 * sc.T / 2 + sc.T / 100) := by gcongr
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; congr 1; ring
  have kernel_nonzero_2 : ∀ α, NeZero (K * Q α) := fun α => ⟨(Nat.mul_pos abs_norm_pos_3 (h_log_height_nonneg_2 α)).ne'⟩
  have hF : ∀ α, Nonempty (w.field_sieve_data sc' (K * Q α) (st α)) := fun α =>
    h_move_eq_2 (st α) (K * Q α) (monotone_sequence_condition_2.property_upward_closed (h_set_eq_singleton.iterative_join α) h_set_eq_singleton.depth) (h_set_eq_singleton.tiles α) (h_set_eq_singleton.le_one α)
      (h_beta_sq_le_lo α) (h_hi_sq_le α)
  refine ⟨sc', fun α => K * Q α, kernel_nonzero_2, fun α => (hF α).some, hω, hn, hlo, hY, ?_, hee, h_iso, hτ, parameter_constraints_main,
    ?_, ?_, ?_⟩
  · rw [h_indep_family_2]
    nlinarith
  · intro α
    show Real.exp (sc.T / 100) * sc.T ^ c ≤ ((K * Q α : ℕ) : ℝ)
    push_cast
    calc Real.exp (sc.T / 100) * sc.T ^ c ≤ Real.exp (3 * sc.T / 2) * Q α :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (h_continuous_3 α) (pow_nonneg (by linarith) _)
            (Real.exp_pos _).le
      _ ≤ K * Q α := mul_le_mul_of_nonneg_right hK1 (q_pos_3 α).le
  · intro α
    show Real.log ((K * Q α : ℕ) : ℝ) ≤ 2 * sc.T
    have hp : (0 : ℝ) < ((K * Q α : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos abs_norm_pos_3 (h_log_height_nonneg_2 α)
    calc Real.log ((K * Q α : ℕ) : ℝ) ≤ Real.log (Real.exp (2 * sc.T)) := Real.log_le_log hp (h_hi_sq_le α)
      _ = 2 * sc.T := Real.log_exp _
  · intro π
    have hg := h_set_eq_singleton.j_n_bound π
    show H * (g.β * sc.T) ^ c * 1 * ((K * Q (e.lo π) : ℕ) : ℝ) ≤ ((K * Q (e.up π) : ℕ) : ℝ)
    push_cast
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc H * (g.β * sc.T) ^ c * 1 * (K * Q (e.lo π)) = K * (H * (g.β * sc.T) ^ c * 1 * Q (e.lo π)) := by ring
      _ ≤ K * Q (e.up π) := mul_le_mul_of_nonneg_left hg hK0

end spectral_character_approximation.global_zeta_properties
