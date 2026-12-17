module
public import Proofs.clamped_ramp_bounds
public import Proofs.bump_function_sums
public import Proofs.sieve_parameter_context
public import Proofs.exponential_interval_bounds
public import Proofs.integral_exp_log_bounds
public import Proofs.integral_splitting_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve

open step_function_integral_and_exponential_bounds in
theorem exponential_sum_estimate {e : ℝ → ℝ} (he : bump_function_properties_additive_combinatorics_sieve (1 / 20) e) (g : Parameters) {A m : ℕ} (hA : 1 ≤ A) (hm : 2 ≤ m) {j₀ M a : ℝ} (sieve_bound_2 : 0 < j₀) (hM : 8 * j₀ ≤ M)
    (ha : 8 * M ≤ a) (hβ : g.β ≤ j₀ / 3) (hK : 2 * a ≤ g.β * Real.exp (g.K * g.η))
    (hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹) :
    let h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹
    let β' : ℝ := j₀ / 2
    let j₂ : ℤ := ⌊Real.log (M / β') / h₀⌋
    let j₃ : ℤ := ⌊Real.log (a / β') / h₀⌋
    let weighted_avg_fn : ℝ → ℝ := weighted_average_with_threshold e (1 / 20) h₀ β' 0 j₂
    let h_weighted_avg : ℝ → ℝ := weighted_average_with_threshold e (1 / 20) h₀ β' j₂ j₃
    ∃ (iA commuting_subalgebra_def : ℕ → ℕ),
      (∀ α < A, iA α ≤ commuting_subalgebra_def α ∧ commuting_subalgebra_def α ≤ g.K ∧
        0.8 * M ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ 1.3 * M * Real.exp g.η ∧
        0.8 * a ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η) ∧ g.β * Real.exp (commuting_subalgebra_def α * g.η) ≤ 1.3 * a * Real.exp g.η) ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
          (orbit_set_def A α (h_weighted_avg μ) - g.interval_indicator_sum (iA α) (commuting_subalgebra_def α) 0 μ) ^ 2 / μ ≤ 2 + 4 * A * g.η ∧
      A * ∫ μ in Set.Ioi (0 : ℝ), h_weighted_avg μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (commuting_subalgebra_def α * g.η) + 2 * a ∧
      ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi j₀,
          (orbit_set_def A (A - 1 - α) (weighted_avg_fn μ) - if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ ≤
        2 + 2 * A * g.η ∧
      ∀ μ, μ ≤ j₀ / 3 → weighted_avg_fn μ = 0 := by
  intro h₀ β' j₂ j₃ weighted_avg_fn h_weighted_avg
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hh : 0 < h₀ := by show 0 < ((m : ℝ) ^ 40)⁻¹; positivity
  have hh' : h₀ ≤ 1 / 40000 := by
    show ((m : ℝ) ^ 40)⁻¹ ≤ 1 / 40000
    have h_bound_78 : (40000 : ℝ) ≤ (m : ℝ) ^ 40 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm' 40)
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_bound_78
  have hβ' : 0 < β' := by show 0 < j₀ / 2; positivity
  have j_zero_eq_two_beta_prime : j₀ = 2 * β' := by show j₀ = 2 * (j₀ / 2); ring
  have omega1_relation : 0 < M := by linarith
  have ha0 : 0 < a := by linarith
  have deriv_adjoin := g.beta_pos_x
  have h_remainder_14 := g.h_eta_pos_3
  have g_eq_eta := g.eta_bound_5
  have exp_eta_bound : Real.exp g.η ≤ 10 / 9 := exp_le_upper_bound_small_x (by linarith)
  have hρ := half_over_twenty_times_h_leq_bound hh
  have h_delta_bound_3 : (0 : ℝ) ≤ (ceil_eta_over_h (1 / 20) h₀ : ℝ) := Nat.cast_nonneg _
  have block_action_eq : β' * Real.exp (Real.log (M / β')) = M := by
    rw [Real.exp_log (div_pos omega1_relation hβ')]; field_simp
  have h_analytic_at : β' * Real.exp (Real.log (a / β')) = a := by
    rw [Real.exp_log (div_pos ha0 hβ')]; field_simp
  have hj₂ : (j₂ : ℝ) ≤ Real.log (M / β') / h₀ := Int.floor_le _
  have log_ratio_lt_floor_2 : Real.log (M / β') / h₀ < (j₂ : ℝ) + 1 := Int.lt_floor_add_one _
  have hj₃ : (j₃ : ℝ) ≤ Real.log (a / β') / h₀ := Int.floor_le _
  have log_ratio_lt_floor : Real.log (a / β') / h₀ < (j₃ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hj₂ hj₃
  rw [div_lt_iff₀ hh, add_mul, one_mul] at log_ratio_lt_floor_2 log_ratio_lt_floor
  have h_extend_scalars_2 : 15 / 16 ≤ Real.log (M / β') := by
    have pow_k_eq_16 : (16 : ℝ) ≤ M / β' := by rw [le_div_iff₀ hβ']; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < M / β' by positivity)
    have h2 : (M / β')⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) pow_k_eq_16
    linarith
  have h_analytic_on_ball_2 : Real.log (M / β') + 7 / 8 ≤ Real.log (a / β') := by
    have e : a / β' = a / M * (M / β') := by field_simp
    have z_sub_x_ne_zero : (8 : ℝ) ≤ a / M := by rw [le_div_iff₀ omega1_relation]; linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < a / M by positivity)
    have h2 : (a / M)⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) z_sub_x_ne_zero
    rw [e, Real.log_mul (by positivity) (by positivity)]
    linarith
  have sieve_nonzero_cond : j₂ + (ceil_eta_over_h (1 / 20) h₀ : ℤ) < j₃ - ceil_eta_over_h (1 / 20) h₀ := by
    have : ((j₂ + ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) < ((j₃ - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) := by
      push_cast
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc hh.le
      rw [sub_mul, add_mul] at this
      linarith
    exact_mod_cast this
  have h_j2_nonneg : 0 ≤ j₂ := by
    have : (0 : ℝ) ≤ j₂ := by
      by_contra hc
      push Not at hc
      have := mul_neg_of_neg_of_pos hc hh
      linarith
    exact_mod_cast this
  have hj₂₃ : j₂ ≤ j₃ := by omega
  have s_in_range : ∀ s : ℤ, j₂ - (ceil_eta_over_h (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₂ + ceil_eta_over_h (1 / 20) h₀ →
      9 / 10 * M ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * M := by
    intro s h1 h2
    have h_coeff_eq_15 : (j₂ : ℝ) - (ceil_eta_over_h (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₂ : ℝ) + (ceil_eta_over_h (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right h_coeff_eq_15 hh.le
    have double_poly_map := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at double_poly_map
    exact exp_approximation_bounds hβ' block_action_eq (by linarith) (by linarith)
  have witt_congruence_pair_3 : ∀ s : ℤ, j₃ - (ceil_eta_over_h (1 / 20) h₀ : ℤ) ≤ s → s ≤ j₃ + ceil_eta_over_h (1 / 20) h₀ →
      9 / 10 * a ≤ β' * Real.exp (s * h₀) ∧ β' * Real.exp (s * h₀) ≤ 10 / 9 * a := by
    intro s h1 h2
    have h_coeff_eq_15 : (j₃ : ℝ) - (ceil_eta_over_h (1 / 20) h₀ : ℝ) ≤ s := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (j₃ : ℝ) + (ceil_eta_over_h (1 / 20) h₀ : ℝ) := by exact_mod_cast h2
    have m1 := mul_le_mul_of_nonneg_right h_coeff_eq_15 hh.le
    have double_poly_map := mul_le_mul_of_nonneg_right h2' hh.le
    rw [sub_mul] at m1
    rw [add_mul] at double_poly_map
    exact exp_approximation_bounds hβ' h_analytic_at (by linarith) (by linarith)
  have h_exp_monotone : ∀ s t : ℤ, s ≤ t → β' * Real.exp (s * h₀) ≤ β' * Real.exp (t * h₀) := fun s t hst =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hst) hh.le)) hβ'.le
  have hpq : ∀ α : ℕ, ∃ p q : ℤ, α < A → (j₂ - (ceil_eta_over_h (1 / 20) h₀ : ℤ) ≤ p ∧
      p ≤ j₂ + ceil_eta_over_h (1 / 20) h₀ ∧ j₃ - (ceil_eta_over_h (1 / 20) h₀ : ℤ) ≤ q ∧
      q ≤ j₃ + ceil_eta_over_h (1 / 20) h₀ ∧ ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * h_weighted_avg μ ↔
        β' * Real.exp (p * h₀) ≤ μ ∧ μ < β' * Real.exp (q * h₀))) := by
    intro α
    by_cases hα : α < A
    · obtain ⟨p, q, h⟩ := exponential_interval_characterization he hh hh' hβ' sieve_nonzero_cond hα
      exact ⟨p, q, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hα⟩
  choose p q hpq using hpq
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ α, u α = β' * Real.exp (p α * h₀) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : ℕ → ℝ, ∀ α, v α = β' * Real.exp (q α * h₀) := ⟨_, fun _ => rfl⟩
  have hu1 : ∀ α < A, 9 / 10 * M ≤ u α ∧ u α ≤ 10 / 9 * M := fun α hα => by
    rw [hu]; exact s_in_range _ (hpq α hα).1 (hpq α hα).2.1
  have hv1 : ∀ α < A, 9 / 10 * a ≤ v α ∧ v α ≤ 10 / 9 * a := fun α hα => by
    rw [boolean_component_weight]; exact witt_congruence_pair_3 _ (hpq α hα).2.2.1 (hpq α hα).2.2.2.1
  have hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * h_weighted_avg μ ↔ u α ≤ μ ∧ μ < v α) :=
    fun α hα μ hμ => by rw [hu, boolean_component_weight]; exact (hpq α hα).2.2.2.2 μ hμ
  have h_j_bound : ∀ α < A, β' * Real.exp (((j₃ - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ v α :=
    fun α hα => by rw [boolean_component_weight]; exact h_exp_monotone _ _ (hpq α hα).2.2.1
  have h_lattice_mem_2 : ∀ α < A, g.β ≤ u α := fun α hα => by linarith [(hu1 α hα).1]
  have huv : ∀ α < A, u α ≤ v α := fun α hα => by linarith [(hu1 α hα).2, (hv1 α hα).1]
  have u_pos : ∀ α < A, 0 < u α := fun α hα => by linarith [h_lattice_mem_2 α hα]
  have h_v_pos_2 : ∀ α < A, 0 < v α := fun α hα => by linarith [h_lattice_mem_2 α hα, huv α hα]
  obtain ⟨iA, h_compat⟩ : ∃ iA : ℕ → ℕ, ∀ α, iA α = ⌈Real.log (u α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨commuting_subalgebra_def, htA⟩ : ∃ commuting_subalgebra_def : ℕ → ℕ, ∀ α, commuting_subalgebra_def α = ⌈Real.log (v α / g.β) / g.η⌉₊ := ⟨_, fun _ => rfl⟩
  have hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η :=
    fun α hα => by rw [h_compat]; exact exp_ceil_log_sandwich deriv_adjoin (h_lattice_mem_2 α hα) h_remainder_14
  have hV : ∀ α < A, v α ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η) ∧
      g.β * Real.exp (commuting_subalgebra_def α * g.η) < v α * Real.exp g.η :=
    fun α hα => by rw [htA]; exact exp_ceil_log_sandwich deriv_adjoin (le_trans (h_lattice_mem_2 α hα) (huv α hα)) h_remainder_14
  have is_match_at : ∀ α < A, iA α ≤ commuting_subalgebra_def α := fun α hα => by
    rw [h_compat, htA]; exact ceil_log_monotone_in_argument deriv_adjoin (u_pos α hα) (huv α hα) h_remainder_14
  have weighted_sum_bound_sieve_approximation_implications : ∀ α < A, commuting_subalgebra_def α ≤ g.K := fun α hα => by
    rw [htA]; exact ceil_log_upper_bound deriv_adjoin (h_v_pos_2 α hα) h_remainder_14 (by linarith [(hv1 α hα).2])
  have hx : ∀ μ, h_weighted_avg μ ∈ Set.Icc 0 1 := in_unit_interval_step_function_integral_and_exponential_bounds he hh hh' j₂ j₃
  have h_valuation_filtration_2 : ∀ μ, 0 < μ → 0 < h_weighted_avg μ → h_weighted_avg μ < 1 →
      (β' * Real.exp (((j₂ - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₂ + ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ∨
      (β' * Real.exp (((j₃ - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ μ ∧
        μ ≤ β' * Real.exp (((j₃ + ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀)) := by
    intro μ hμ h0 h1
    rcases mu_in_j2_or_j3_exponential_interval he hh hh' hβ' j₂ j₃ hμ h0 h1 with h | h
    · exact Or.inl ⟨h.1, h.2.le⟩
    · exact Or.inr ⟨h.1, h.2.le⟩
  have hP₁ : 0 < β' * Real.exp (((j₂ - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have hP₂ : 0 < β' * Real.exp (((j₃ - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) := by positivity
  have h_p1_le_q1 := h_exp_monotone (j₂ - ceil_eta_over_h (1 / 20) h₀) (j₂ + ceil_eta_over_h (1 / 20) h₀) (by omega)
  have hp2_le_q2 := h_exp_monotone (j₃ - ceil_eta_over_h (1 / 20) h₀) (j₃ + ceil_eta_over_h (1 / 20) h₀) (by omega)
  have h_eval_eq_13 : ∀ s : ℤ, Real.log (β' * Real.exp (((s + ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀)) -
      Real.log (β' * Real.exp (((s - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀)) ≤ 1 := by
    intro s
    rw [log_mul_exp_simplify hβ', log_mul_exp_simplify hβ']
    push_cast
    linarith
  have eta_sq_eq_sum : (0 : ℝ) ≤ A * g.η := by positivity
  refine ⟨iA, commuting_subalgebra_def, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    have point_eight_eq : (0.8 : ℝ) = 4 / 5 := by norm_num
    have dot_product_expand : (1.3 : ℝ) = 13 / 10 := by norm_num
    rw [point_eight_eq, dot_product_expand]
    have norm_sum_eq_m := mul_le_mul_of_nonneg_right (hu1 α hα).2 (Real.exp_pos g.η).le
    have hae := mul_le_mul_of_nonneg_right (hv1 α hα).2 (Real.exp_pos g.η).le
    have h_nonneg_exp : 0 ≤ M * Real.exp g.η := by positivity
    have h_nonneg_exp_2 : 0 ≤ a * Real.exp g.η := by positivity
    refine ⟨is_match_at α hα, weighted_sum_bound_sieve_approximation_implications α hα, ?_, ?_, ?_, ?_⟩
    · linarith [(hu1 α hα).1, (hU α hα).1]
    · linarith [(hU α hα).2]
    · linarith [(hv1 α hα).1, (hV α hα).1]
    · linarith [(hV α hα).2]
  · refine le_trans (weighted_integral_bound_step_function_integral_and_exponential_bounds g (φ := h_weighted_avg) (kernel_measurable _ _ _ _ _ _) hx h_valuation_filtration_2 hP₁ hP₂
      h_p1_le_q1 hp2_le_q2 u v iA commuting_subalgebra_def hI u_pos h_v_pos_2 hU hV is_match_at) ?_
    linarith [h_eval_eq_13 j₂, h_eval_eq_13 j₃]
  · refine integral_partition_bound g hx (fun μ hμ => ?_) (by linarith) (fun μ hμ h0 => ?_) u v commuting_subalgebra_def hI
      (fun α hα => (hV α hα).1)
    · show weighted_average_with_threshold e (1 / 20) h₀ β' j₂ j₃ μ = 0
      rw [weighted_average_with_threshold, if_neg (not_lt.2 hμ)]
    · have h1 := mu_upper_bound_j3_exponential he hh hβ' j₂ j₃ hμ h0
      have h2 := (witt_congruence_pair_3 (j₃ + ceil_eta_over_h (1 / 20) h₀) (by omega) le_rfl).2
      linarith
  · refine le_trans (integral_bound_with_splitting g (φ := h_weighted_avg) (ψ := weighted_avg_fn) (kernel_measurable _ _ _ _ _ _) hx
      h_valuation_filtration_2 hP₁ hP₂ h_p1_le_q1 hp2_le_q2 u v iA hI u_pos hU sieve_bound_2 ?_) ?_
    · intro μ hμ
      have hμ0 : 0 < μ := by linarith
      by_cases hR : μ < β' * Real.exp (((j₃ - ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀)
      · left
        refine ⟨complement_identity_step_function_integral_and_exponential_bounds he hh hh' hβ' h_j2_nonneg hj₂₃ hμ0 ?_ hR, fun α hα => lt_of_lt_of_le hR (h_j_bound α hα)⟩
        have e1 : Real.exp (((ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℝ) * h₀) ≤ 10 / 9 :=
          exp_le_upper_bound_small_x (by push_cast; linarith)
        have := mul_le_mul_of_nonneg_left e1 hβ'.le
        linarith
      · right
        push Not at hR
        refine ⟨zero_above_exponential he hh hβ' j₂ hμ0 (le_trans (h_exp_monotone _ _ (by omega)) hR), fun α hα => ?_⟩
        have h1 := (hU α hα).2
        have h2 := mul_le_mul (hu1 α hα).2 exp_eta_bound (Real.exp_pos _).le (by positivity)
        have h3 := (witt_congruence_pair_3 (j₃ - ceil_eta_over_h (1 / 20) h₀) le_rfl (by omega)).1
        linarith
    · linarith [h_eval_eq_13 j₂, h_eval_eq_13 j₃]
  · intro μ hμ
    refine zero_below_negative_exponential he hh hβ' j₂ ?_
    have e1 : 9 / 10 ≤ Real.exp (((-(ceil_eta_over_h (1 / 20) h₀ : ℤ) : ℤ) : ℝ) * h₀) :=
      exp_ge_lower_bound_small_x (by push_cast; linarith)
    have := mul_le_mul_of_nonneg_left e1 hβ'.le
    linarith

end additive_combinatorics_sieve
