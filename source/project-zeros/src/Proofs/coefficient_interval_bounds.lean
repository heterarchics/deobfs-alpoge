module

public import Proofs.energy_estimate_sieve
public import Proofs.admissible_parameters
public import Proofs.multidim_sieve_data

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.coefficient_interval_support_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem lo_bounded_by_Y (sc : sieve_parameter_context) : sc.lo ≤ sc.Y := by
  have kernel_nonzero_2 : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := kernel_nonzero_2
  exact (sc.scaled_component_has P hP).1.trans (sc.scaled_component_has P hP).2

theorem log_ceil_interval_membership {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) {i : ℕ}
    (hμ : μ ∈ Set.Ioc (h * Real.exp (i * η)) (h * Real.exp ((i + 1) * η))) :
    0 < μ ∧ ⌈Real.log (μ / h) / η⌉ - 1 = (i : ℤ) := by
  obtain ⟨h1, h2⟩ := hμ
  have mu_pos : 0 < μ := lt_trans (by positivity) h1
  refine ⟨mu_pos, ?_⟩
  have hq : 0 < μ / h := div_pos mu_pos hh
  have l1 : (i : ℝ) * η < Real.log (μ / h) := by
    rw [Real.lt_log_iff_exp_lt hq, lt_div_iff₀ hh]
    linarith [mul_comm h (Real.exp (i * η))]
  have choice_q_H_pi_bound : Real.log (μ / h) ≤ ((i : ℝ) + 1) * η := by
    rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh]
    linarith [mul_comm h (Real.exp ((i + 1) * η))]
  have a1 : (i : ℝ) < Real.log (μ / h) / η := by rw [lt_div_iff₀ hη]; exact l1
  have a2 : Real.log (μ / h) / η ≤ (i : ℝ) + 1 := by rw [div_le_iff₀ hη]; exact choice_q_H_pi_bound
  have hc : ⌈Real.log (μ / h) / η⌉ = (i : ℤ) + 1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  omega

theorem interval_membership_from_ceil {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ)
    (hk : 0 ≤ ⌈Real.log (μ / h) / η⌉ - 1) :
    μ ∈ Set.Ioc (h * Real.exp (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) * η))
      (h * Real.exp ((((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) + 1) * η)) := by
  have hc : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℝ) = ((⌈Real.log (μ / h) / η⌉ : ℤ) : ℝ) - 1 := by
    have h1 : (((⌈Real.log (μ / h) / η⌉ - 1).toNat : ℕ) : ℤ) = ⌈Real.log (μ / h) / η⌉ - 1 :=
      Int.toNat_of_nonneg hk
    exact_mod_cast h1
  rw [hc]
  have c1 := Int.ceil_lt_add_one (Real.log (μ / h) / η)
  have c2 := Int.le_ceil (Real.log (μ / h) / η)
  have hq : 0 < μ / h := div_pos hμ hh
  have l1 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η < Real.log (μ / h) := by
    have h3 : ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) < Real.log (μ / h) / η := by linarith
    rwa [lt_div_iff₀ hη] at h3
  have choice_q_H_pi_bound : Real.log (μ / h) ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η := by
    have h3 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) := by linarith
    rwa [div_le_iff₀ hη] at h3
  constructor
  · have h4 := (Real.lt_log_iff_exp_lt hq).1 l1
    rw [lt_div_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1) * η))]
  · have h4 := (Real.log_le_iff_le_exp hq).1 choice_q_H_pi_bound
    rw [div_le_iff₀ hh] at h4
    linarith [mul_comm h (Real.exp (((⌈Real.log (μ / h) / η⌉ : ℝ) - 1 + 1) * η))]

theorem nonzero_coefficient_in_interval {h η : ℝ} {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : Parameters) (deriv_adjoin : g.β = h) (h_remainder_9 : g.η = η) {j : ℕ} {μ : ℝ} (kernel_nonzero_2 : P.iterative_join h η j μ ≠ 0) :
    ∃ i ∈ Finset.Ico 0 (0 + k₁.toNat), μ ∈ g.pairing_map i := by
  have hh : 0 < h := deriv_adjoin ▸ g.beta_pos_x
  have hη : 0 < η := h_remainder_9 ▸ g.h_eta_pos_4
  unfold grid_function_type.iterative_join at kernel_nonzero_2
  split_ifs at kernel_nonzero_2 with hμ
  · obtain ⟨h1, h2⟩ := hP.2.2.2 _ _ kernel_nonzero_2
    refine ⟨(⌈Real.log (μ / h) / η⌉ - 1).toNat, ?_, ?_⟩
    · simp only [Finset.mem_Ico, zero_add]
      omega
    · unfold Parameters.pairing_map
      rw [deriv_adjoin, h_remainder_9]
      exact interval_membership_from_ceil hh hη hμ (by omega)
  · exact absurd rfl kernel_nonzero_2

theorem coefficient_support_bound {h η : ℝ} {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (hk₀ : 0 ≤ k₀)
    (g : Parameters) (deriv_adjoin : g.β = h) (h_remainder_9 : g.η = η) (h_le_add : g.K = k₁.toNat) : g.consistent_weighting (P.iterative_join h η) := by
  have hh : 0 < h := deriv_adjoin ▸ g.beta_pos_x
  have hη : 0 < η := h_remainder_9 ▸ g.h_eta_pos_4
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hoff => ?_⟩
  · unfold Parameters.pairing_map at hμ hμ'
    rw [deriv_adjoin, h_remainder_9] at hμ hμ'
    obtain ⟨p1, e1⟩ := log_ceil_interval_membership hh hη hμ
    obtain ⟨p2, e2⟩ := log_ceil_interval_membership hh hη hμ'
    unfold grid_function_type.iterative_join
    simp only [p1, p2, ↓reduceIte, e1, e2]
  · by_contra kernel_nonzero_2
    obtain ⟨i, hi, hmem⟩ := nonzero_coefficient_in_interval hP hk₀ g deriv_adjoin h_remainder_9 kernel_nonzero_2
    simp only [Finset.mem_Ico, zero_add] at hi
    exact hoff i (h_le_add ▸ hi.2) hmem

theorem coefficient_bounded_by_one_coefficient_interval_support_bounds {h η : ℝ} {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) :
    decreasing_truncated_sequence_prop m (P.iterative_join h η) ∧ ∀ j μ, P.iterative_join h η j μ ≤ 1 := by
  have hle : ∀ j μ, P.iterative_join h η j μ ≤ 1 := by
    intro j μ
    unfold grid_function_type.iterative_join
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨⟨fun j => ?_, ⟨1, hle⟩, fun j μ => ?_, fun j hj => ?_⟩, hle⟩
  · unfold grid_function_type.iterative_join
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_of_countable fun z : ℤ => P j (z - 1)).comp
      (((Real.measurable_log.comp (measurable_id.div_const h)).div_const η).ceil)
  · unfold grid_function_type.iterative_join
    split_ifs
    · exact hP.1 _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold grid_function_type.iterative_join
    split_ifs
    · exact hP.2.2.1 _ _ hj
    · rfl

theorem embedding_preserves_ordering {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] (e : root_continuity_and_factorization Pl h_pl_type σ) {h η : ℝ}
    {A : ℝ≥0} {f : σ → ℤ → ℕ} (hA1 : 1 / 2 ≤ A) (hA2 : A ≤ 1)
    (intertwining_structured_decomposition_partition_3 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1) :
    global_zeta_properties.st_monotone_gap_condition e (approx_bound_fn h η (step_indicator_matrix A f)) := by
  have lift_seq_eq_upper : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hA1
  intro π j μ
  simp only [approx_bound_fn, step_indicator_matrix, scale_predicate, grid_function_type.iterative_join, grid_function_type.exists_J_prime_halved]
  by_cases h0 : 0 < μ
  · simp only [h0, ↓reduceIte]
    obtain ⟨p1, p2⟩ := intertwining_structured_decomposition_partition_3 π (⌈Real.log (μ / h) / η⌉ - 1)
    generalize f (e.lo π) (⌈Real.log (μ / h) / η⌉ - 1) = a at p1 p2 ⊢
    generalize f (e.up π) (⌈Real.log (μ / h) / η⌉ - 1) = b at p1 p2 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs <;> first | omega | simp
    · split_ifs <;> first | omega | simp
    · split_ifs <;> simp [hA2]
    · split_ifs <;> first | omega | (simp; done) | (simp; right; linarith)
  · simp [h0]

end spectral_character_approximation.coefficient_interval_support_bounds
