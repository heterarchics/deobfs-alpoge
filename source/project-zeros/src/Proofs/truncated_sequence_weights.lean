module

public import Proofs.sieve_cone_construction
public import Proofs.step_function_evaluation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace truncated_sequence_sum_coefficient_bounds

theorem cone_sum_admissible {n : ℕ} {σ : Type} (s : Finset σ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, decreasing_truncated_sequence_prop n (a i)) :
    decreasing_truncated_sequence_prop n (∑ i ∈ s, a i) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ m μ, (∑ i ∈ s, a i) m μ = ∑ i ∈ s, a i m μ := fun m μ => by
    simp only [Finset.sum_apply]
  refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
  · have e : (∑ i ∈ s, a i) m = fun μ => ∑ i ∈ s, a i m μ := funext (homogeneous_form_eval_diophantine_approximation_main_2 m)
    rw [e]
    exact Finset.measurable_sum _ fun i _ => (ha i).1 m
  · choose B hB using fun i => (ha i).2.1
    exact ⟨∑ i ∈ s, B i, fun m μ => by
      rw [homogeneous_form_eval_diophantine_approximation_main_2]
      exact Finset.sum_le_sum fun i _ => hB i m μ⟩
  · rw [homogeneous_form_eval_diophantine_approximation_main_2, homogeneous_form_eval_diophantine_approximation_main_2]
    exact Finset.sum_le_sum fun i _ => (ha i).2.2.1 m μ
  · funext μ
    rw [homogeneous_form_eval_diophantine_approximation_main_2, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [(ha i).2.2.2 m hm, Pi.zero_apply]

theorem support_bounded_coefficient {g : ℤ → ℕ} {n : ℕ} {β₀ η : ℝ} (hη : 0 < η) (hle : ∀ τ, g τ ≤ n)
    (hsupp : ∀ τ, g τ ≠ 0 → 0 ≤ τ ∧ (τ + 1) * η ≤ β₀) : (grid_function_type.exists_J_prime_halved g).valid_encoding_structure_conditional_midpoint_protocol n 0 ⌈β₀ / η⌉ := by
  refine ⟨fun τ a b hab => ?_, fun j τ => ?_, fun j τ hj => ?_, fun j τ kernel_nonzero_2 => ?_⟩
  · simp only [grid_function_type.exists_J_prime_halved]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [grid_function_type.exists_J_prime_halved]
    split_ifs <;> first | exact le_rfl | exact zero_le_one
  · simp only [grid_function_type.exists_J_prime_halved]
    exact if_neg (by have := hle τ; omega)
  · have hg : g τ ≠ 0 := by
      intro h0
      apply kernel_nonzero_2
      simp only [grid_function_type.exists_J_prime_halved, h0]
      exact if_neg (Nat.not_lt_zero _)
    obtain ⟨h0, h1⟩ := hsupp τ hg
    have h2 : ((τ : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ hη).2 h1
    have h3 : (((τ + 1 : ℤ)) : ℝ) ≤ ((⌈β₀ / η⌉ : ℤ) : ℝ) := by
      push_cast
      exact h2.trans (Int.le_ceil _)
    have h4 : τ + 1 ≤ ⌈β₀ / η⌉ := by exact_mod_cast h3
    exact ⟨h0, by omega⟩

end truncated_sequence_sum_coefficient_bounds

open truncated_sequence_sum_coefficient_bounds

theorem binary_valued_function_binomial_matrix_interpolation_properties {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    weight_function_for_triple f h η β j μ = 0 ∨ weight_function_for_triple f h η β j μ = 1 := by
  unfold weight_function_for_triple grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
  split_ifs <;> simp

theorem slice_nonzero_mu_bounds (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {ω : prime_weight_structure} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : parameter_conditions ω n k f β₀ h η)
    {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) (kernel_nonzero_2 : weight_function_for_triple f h η β j μ ≠ 0) :
    μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ) ∧ h ≤ μ ∧ μ ≤ 1.4 * h := by
  obtain ⟨hh, hη, -, -, h_ball_bound_2, hβ₀, h1, two_p_ne_zero⟩ := hw
  obtain ⟨-, hS⟩ := h_ball_bound_2 β.1
  have hμ : 0 < μ := by
    by_contra hμ
    apply kernel_nonzero_2
    simp [weight_function_for_triple, grid_function_type.iterative_join, hμ]
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (μ / h) / η := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ⌈x⌉ - 1 := ⟨_, rfl⟩
  have hj : j < f β.1 τ - (β.2.1 : ℕ) := by
    by_contra hj
    apply kernel_nonzero_2
    simp only [weight_function_for_triple, grid_function_type.iterative_join, grid_function_type.exists_J_prime_halved, if_pos hμ, ← hx, ← hτ]
    exact if_neg hj
  obtain ⟨h0, hle⟩ := hS τ (by omega)
  have hc : ((⌈x⌉ : ℤ) : ℝ) = (τ : ℝ) + 1 := by
    rw [hτ]
    push_cast
    ring
  have hxpos : 0 < x := Int.ceil_pos.1 (by omega)
  have h_point_lift : x * η ≤ β₀ :=
    calc x * η ≤ ((⌈x⌉ : ℤ) : ℝ) * η := mul_le_mul_of_nonneg_right (Int.le_ceil x) hη.le
      _ = ((τ : ℝ) + 1) * η := by rw [hc]
      _ ≤ β₀ := hle
  have nonvanishing_log_representation : x * η = Real.log (μ / h) := by
    rw [hx]
    exact div_mul_cancel₀ _ hη.ne'
  have hq : 0 < μ / h := div_pos hμ hh
  have h_lam_pos : 0 < Real.log (μ / h) := nonvanishing_log_representation ▸ mul_pos hxpos hη
  have hgt : 1 < μ / h := by
    have e := Real.exp_lt_exp.2 h_lam_pos
    rwa [Real.exp_zero, Real.exp_log hq] at e
  have obtain_component : h < μ := (one_lt_div hh).1 hgt
  have one_minus_s_sq : Real.log (μ / h) ≤ Real.log 1.4 := by
    have e := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.4 by norm_num)
    have e2 : (1 : ℝ) / 100 ≤ 1 - (1.4 : ℝ)⁻¹ := by norm_num
    linarith
  have bound_monotone_exponent : μ / h ≤ 1.4 := (Real.log_le_log_iff hq (by norm_num)).1 one_minus_s_sq
  have h_upper_bound_15 : μ ≤ 1.4 * h := (div_le_iff₀ hh).1 bound_monotone_exponent
  have h_nonvanishing_9 := two_p_ne_zero P hP
  rw [hW.1]
  exact ⟨⟨by linarith, by linarith⟩, obtain_component.le, h_upper_bound_15⟩

theorem subadditivity_inequality_binomial_matrix_interpolation_properties {ω : prime_weight_structure} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : parameter_conditions ω n k f β₀ h η) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    weight_function_for_triple f h η β j μ + weight_function_sum_over_finite (n := k) f h η β.1 (j + 1) μ ≤ weight_function_sum_over_finite (n := k) f h η β.1 j μ := by
  obtain ⟨-, -, -, -, h_ball_bound_2, -⟩ := hw
  obtain ⟨hF, -⟩ := h_ball_bound_2 β.1
  have hβ := β.2.1.isLt
  by_cases hμ : 0 < μ
  · simp only [weight_function_for_triple, weight_function_sum_over_finite, Finset.sum_apply, grid_function_type.iterative_join, grid_function_type.exists_J_prime_halved, hμ, ↓reduceIte]
    generalize ⌈Real.log (μ / h) / η⌉ - 1 = τ
    have pow_ne_zero_2 := hF τ
    have split : ∀ x : Fin k, (if j < f β.1 τ - (x : ℕ) then (1 : ℝ≥0) else 0) =
        (if j + 1 < f β.1 τ - (x : ℕ) then 1 else 0) + (if f β.1 τ - (x : ℕ) = j + 1 then 1 else 0) := by
      intro x
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_add_distrib, add_comm]
    refine add_le_add le_rfl ?_
    split_ifs with hj
    · have hk : f β.1 τ - j - 1 < k := by omega
      have key : (1 : ℝ≥0) = (fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
          ⟨f β.1 τ - j - 1, hk⟩ := by
        show (1 : ℝ≥0) = if f β.1 τ - (f β.1 τ - j - 1) = j + 1 then 1 else 0
        rw [if_pos (by omega)]
      exact le_trans (le_of_eq key) (Finset.single_le_sum
        (f := fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
        (fun _ _ => zero_le) (Finset.mem_univ _))
    · exact zero_le
  · simp [weight_function_for_triple, weight_function_sum_over_finite, Finset.sum_apply, grid_function_type.iterative_join, hμ]

theorem satisfies_property_binomial_matrix_interpolation_properties_2 {ω : prime_weight_structure} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : parameter_conditions ω n k f β₀ h η)
    (β : Fin N × Fin k × Fin M) : decreasing_truncated_sequence_prop n (weight_function_for_triple f h η β) := by
  obtain ⟨-, hη, -, main_result_q_submodule_and_formal_series, h_ball_bound_2, -⟩ := hw
  obtain ⟨hF, hS⟩ := h_ball_bound_2 β.1
  exact grid_function_type.S_is (support_bounded_coefficient hη (fun τ => by have := hF τ; omega)
    (fun τ kernel_nonzero_2 => hS τ (by omega))) h η

theorem satisfies_property_binomial_matrix_interpolation_properties_3 {ω : prime_weight_structure} {n k N : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : parameter_conditions ω n k f β₀ h η)
    (t : Fin N) : decreasing_truncated_sequence_prop n (weight_function_sum_over_finite (n := k) f h η t) := by
  obtain ⟨-, hη, -, main_result_q_submodule_and_formal_series, h_ball_bound_2, -⟩ := hw
  obtain ⟨hF, hS⟩ := h_ball_bound_2 t
  exact cone_sum_admissible _ _ fun k' => grid_function_type.S_is (support_bounded_coefficient hη (fun τ => by have := hF τ; omega)
    (fun τ kernel_nonzero_2 => hS τ (by omega))) h η

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties
