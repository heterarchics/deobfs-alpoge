module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_lattice_existence
public import Proofs.cone_approximation_estimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.lattice_approximation_constructions

theorem weight_bound_implies_vanishing {r : ℕ} {η : ℝ} {k₀ : ℤ} (hr : 1 ≤ r) {ω : grid_function_type} {i : ℕ}
    (hle : ∀ j k, ω j k ≤ sieve_construction_estimates.op_a r η k₀ i j k) : (∀ j k, ω j k ≤ 1) ∧ ∀ j k, r ≤ j → ω j k = 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun j k hj => ?_⟩
  · refine (hle j k).trans ?_
    unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr0]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have iterated_ratio_eq_g : ¬ j < r := by omega
    unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
    split_ifs <;> simp_all

theorem truncated_weight_vanishes {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {T : grid_function_type}
    (hT : ∀ j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → T j k = 0) {μ : ℝ} (hμ : μ < 6 / 5 * h) (j : ℕ) :
    T.iterative_join h η j μ = 0 := by
  unfold grid_function_type.iterative_join
  split_ifs with h0
  · apply hT
    intro hB
    have hk : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) < Real.log (μ / h) / η := by
      push_cast
      linarith [Int.ceil_lt_add_one (Real.log (μ / h) / η)]
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η < Real.log (μ / h) := (lt_div_iff₀ hη).mp hk
    have h2 : Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < μ / h := by
      calc Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1 : ℤ)) : ℝ) * η) < Real.exp (Real.log (μ / h)) :=
            Real.exp_lt_exp.mpr h1
        _ = μ / h := Real.exp_log (div_pos h0 hh)
    have h3 : μ / h < 6 / 5 := by
      rw [div_lt_iff₀ hh]
      linarith
    linarith [hB.1]
  · rfl

theorem existence_of_truncation_decomposition : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {local_embedding : Φ × Fin (r + 1) → grid_function_type},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    (∀ α j k, (local_embedding α j k : ℝ) ≤ r * ((local_embedding α j k : ℝ) - local_embedding α (j + 1) k)) →
    (∀ α j k, local_embedding α j k ≤ sieve_construction_estimates.op_a r η k₀ α.2 j k) → (∀ α j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → local_embedding α j k = 0) →
    ∀ P ∈ sc.ω.S, ∀ α : Φ × Fin (r + 1), ∃ L : tensor_parameter_structure (P : ℕ) sc.n, (L.a : ℝ) = scaled_height h ∧
      L.b = (local_embedding α).iterative_join h η ∧ L.c = grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * local_embedding α j k) h η ∧
      ∀ j μ, μ ∉ large_mu_set (L.a : ℝ) → L.b j μ = 0 ∧ L.c j μ = 0 := by
  obtain ⟨c, hc⟩ := existence_of_constant_for_main_estimate_cone_approximation_and_weight_bounds
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc local_embedding hN hR hst hle hb P hP α
  obtain ⟨omega_bound_6, h_inr_range⟩ := weight_bound_implies_vanishing hN.h_r_ge_one_2 (hle α)
  obtain ⟨_, hp2, h2, complex_structure_sq, -⟩ := hc hN hR P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have transition_matrix_existence : (k₀ : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hN.k_nonpositive) hη.le
  have exp_nilpotent_intertiner : h * Real.exp (k₀ * η) ≤ h := mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr transition_matrix_existence)
  obtain ⟨L, ha, -, -, hbL, supported_by_k_3⟩ := existence_of_lattice_with_constraints hN (p := (P : ℕ)) (n := sc.n) (lo := 2) le_rfl hp2 hR.r_le
    (by linarith) (fun μ h1 h3 => complex_structure_sq μ (by linarith) (by linarith)) (hst α) omega_bound_6 h_inr_range (hb α)
  refine ⟨L, ha, hbL, supported_by_k_3, fun j μ hμ => ?_⟩
  have hμ' : μ < 6 / 5 * h := by
    simp only [large_mu_set, Set.mem_setOf_eq, not_le] at hμ
    rw [ha] at hμ
    unfold scaled_height at hμ
    norm_num at hμ
    linarith
  refine ⟨?_, ?_⟩
  · rw [hbL]
    exact truncated_weight_vanishes hh hη (hb α) hμ' j
  · rw [supported_by_k_3]
    exact truncated_weight_vanishes hh hη (fun j k hk => by simp [hb α j k hk]) hμ' j

end spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds
