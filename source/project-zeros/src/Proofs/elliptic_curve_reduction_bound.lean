module
public import Proofs.modular_gauss_sum_operations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace modular_reduction_counting_independence

private theorem elliptic_curve_Y_lower_bound (E : main_structure_spectral_character_approximation L) : (7 : ℝ) ≤ E.sc.Y := by
  have kernel_nonzero_2 : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := kernel_nonzero_2
  obtain ⟨-, h2⟩ := E.sc.scaled_component_has P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.prime_lower_bound_2 P hP
  exact h7.trans h2

private theorem cardinality_times_log_top_bound (E : main_structure_spectral_character_approximation L) (hE : E.valid_encoding_structure_conditional_midpoint_protocol 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.lower_bound_z
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [main_structure_spectral_character_approximation.top]
  rw [htop, Real.log_pow]
  have log_witness_bound : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have h_log_bound_166 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_z_nonneg).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_param_12 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ jac_det_field (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (log_witness_bound.trans h_log_bound_166) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h_param_12) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg h_z_nonneg.le (by linarith [E.lower_bound_z] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

private theorem upsilon_bound_by_sqrt_Z (E : main_structure_spectral_character_approximation L) : (E.υ : ℝ) ≤ 1 + 2 * Real.sqrt E.Z := by
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_root_subfield : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.lower_bound_on_M
    have := Real.exp_one_lt_d9
    linarith
  have hpos : (0 : ℝ) < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
  have hle : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.h_pow_le_mul_lo_sq
  have h_beta_sq_le_lo : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hle
    linarith
  have nonvanishing_log_representation := Real.log_le_log hpos hle
  rw [Real.log_pow, Real.log_mul hP0.ne' h_beta_sq_le_lo, Real.log_pow] at nonvanishing_log_representation
  have hs : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have h1 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) := by
    have := E.log_bound_sqrt
    push_cast at nonvanishing_log_representation
    nlinarith
  exact le_of_mul_le_mul_right h1 (by linarith)


theorem ite_equiv : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ m r : ℕ, (m : ℝ) ≤ E.Z → (r : ℝ) ≤ E.Z ^ 3 →
    E.good_norm_condition m r (energy_power_bound E 2) ∧ E.good_norm_condition m r (energy_power_bound E 3) ∧ E.good_norm_condition m r E.top ∧
      E.P ^ r ∣ energy_power_bound E 2 ∧ E.P ^ r ∣ energy_power_bound E 3 ∧ E.P ^ r ∣ E.top ∧
      energy_power_bound E 3 * E.Υ ≤ energy_power_bound E 2 ∧ energy_power_bound E 2 * E.Υ ≤ E.top ∧ energy_power_bound E 2 ≤ E.top ∧
      energy_power_bound E 3 ≤ E.top ∧ r ≤ ⌈E.Z ^ 5⌉₊ := by
  refine ⟨7, fun E hE m r hm hr => ?_⟩
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have z_lower_bound_2 : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_find_spec : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have h_root_subfield : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.lower_bound_on_M
    have := Real.exp_one_lt_d9
    linarith
  set N := ⌈E.Z ^ 5⌉₊ with hN
  have nonvanishing_period : E.Z ^ 5 ≤ (N : ℝ) := Nat.le_ceil _
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hss : Real.sqrt E.Z * Real.sqrt E.Z = E.Z := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt E.Z := by nlinarith
  have evaluation_property : Real.sqrt E.Z ≤ E.Z := by nlinarith
  have ratio_eq_first_third := upsilon_bound_by_sqrt_Z E
  have hZ2 : (15 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  have h_last_result : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
  have h_inj_2 : E.Z ^ 5 = E.Z ^ 3 * E.Z ^ 2 := by ring
  have h_z_cubic_bound : 15 * E.Z ≤ E.Z ^ 3 := by nlinarith
  have h_zsq_le_zcube : E.Z ^ 2 ≤ E.Z ^ 3 := by nlinarith
  have h_z_cubic_le : E.Z ^ 3 * 15 ≤ E.Z ^ 5 := by rw [h_inj_2]; exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have h_scalar_eq : E.Z ^ 2 + 10 * E.Z + 5 ≤ E.Z ^ 5 := by nlinarith
  have h_z_pow_bound_2 : 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by nlinarith
  have h_sum_le_n_2 : (r : ℝ) + 5 * (E.υ : ℝ) + 5 ≤ (N : ℝ) := by nlinarith
  have exp_nilpotent_intertiner : r + 5 * E.υ + 5 ≤ N := by exact_mod_cast h_sum_le_n_2
  have lo_sq_bound : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [main_structure_spectral_character_approximation.Υ]
  have theorem_aux : ∀ j, ((modular_reduction_counting_independence.energy_power_bound E j : ℕ) : ℝ) = (E.P : ℝ) ^ (N - j * E.υ) := fun j => by
    simp [modular_reduction_counting_independence.energy_power_bound, hN]
  have htop : E.top = E.P ^ N := rfl
  have h_pow_lt_one := elliptic_curve_Y_lower_bound E
  have h_log_bounds_2 : Real.log E.sc.Y ≤ Real.sqrt E.Z := E.h_log_bound_2
  have eval_option_bound : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ^ 2 ≤ (E.P : ℝ) ^ (N - 3 * E.υ) := by
    rw [lo_sq_bound, ← Real.log_le_log_iff (mul_pos (pow_pos (by linarith) _) (pow_pos (pow_pos hP0 _) _)) (pow_pos hP0 _),
      Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (pow_pos hP0 _) _).ne']
    simp only [Real.log_pow]
    rw [Nat.cast_sub (by omega)]
    push_cast
    have h_extra_bound_2 : 0 ≤ Real.log E.sc.Y := Real.log_nonneg (by linarith)
    have map_witt_vector_eq : (m : ℝ) * Real.log E.sc.Y ≤ E.Z * Real.sqrt E.Z :=
      mul_le_mul hm h_log_bounds_2 h_extra_bound_2 (by linarith)
    have h_log_upper_bound_3 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right ratio_eq_first_third (by linarith)
    have v_le_bound_expr : E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z ≤ (N : ℝ) := by nlinarith
    have transfer_prop_a : (E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z) * Real.log (E.P : ℝ) ≤ N * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right v_le_bound_expr (by linarith)
    have k_at_least_three : E.Z * Real.sqrt E.Z ≤ E.Z * Real.sqrt E.Z * Real.log (E.P : ℝ) :=
      le_mul_of_one_le_right (by positivity) h_root_subfield
    nlinarith
  have energy_power_bound_2 : ∀ j, 2 ≤ j → j ≤ 3 → E.good_norm_condition m r (modular_reduction_counting_independence.energy_power_bound E j) := fun j hj2 h_coe_eq_j => by
    have j_times_ev_le : j * E.υ ≤ 3 * E.υ := Nat.mul_le_mul_right _ h_coe_eq_j
    have h_mul_le_18 : 2 * E.υ ≤ j * E.υ := Nat.mul_le_mul_right _ hj2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · rw [theorem_aux j]
      refine eval_option_bound.trans (pow_le_pow_right₀ hP1.le (by omega))
    · change E.P ^ r * (E.P ^ E.υ) ^ 2 ≤ E.P ^ (N - j * E.υ)
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right h_find_spec (by omega)
    · change E.P ^ (N - j * E.υ) * E.P ^ E.υ ≤ E.P ^ N
      rw [← pow_add]
      exact Nat.pow_le_pow_right h_find_spec (by omega)
  have h_val_bound_7 : modular_reduction_counting_independence.energy_power_bound E 3 ≤ E.top := Nat.pow_le_pow_right h_find_spec (by omega)
  have h_two_pow_bound : modular_reduction_counting_independence.energy_power_bound E 2 ≤ E.top := Nat.pow_le_pow_right h_find_spec (by omega)
  have det_diophantine : E.good_norm_condition m r (modular_reduction_counting_independence.energy_power_bound E 3) := energy_power_bound_2 3 (by norm_num) le_rfl
  have hS2 : E.good_norm_condition m r (modular_reduction_counting_independence.energy_power_bound E 2) := energy_power_bound_2 2 le_rfl (by norm_num)
  have hST : E.good_norm_condition m r E.top := by
    refine ⟨?_, ?_, Or.inr rfl⟩
    · exact det_diophantine.1.trans (by exact_mod_cast h_val_bound_7)
    · exact det_diophantine.2.1.trans h_val_bound_7
  refine ⟨hS2, det_diophantine, hST, pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), ?_, ?_, h_two_pow_bound,
    h_val_bound_7, by omega⟩
  · change E.P ^ (N - 3 * E.υ) * E.P ^ E.υ ≤ E.P ^ (N - 2 * E.υ)
    rw [← pow_add]
    exact Nat.pow_le_pow_right h_find_spec (by omega)
  · change E.P ^ (N - 2 * E.υ) * E.P ^ E.υ ≤ E.P ^ N
    rw [← pow_add]
    exact Nat.pow_le_pow_right h_find_spec (by omega)

theorem reduction_preserves_relation : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ (m r q q' : ℕ) (a : bounded_measurable_function L), E.parameter_size_constraints_complexity_degree_bounds m a q →
    E.good_norm_condition m r q' → q' ≤ E.top → E.parameter_size_constraints_complexity_degree_bounds m a q' := by
  refine ⟨7, fun E hE m r q q' a unit_factorization_2 h_domain hle => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := unit_factorization_2
  have h_pow_lt_one := elliptic_curve_Y_lower_bound E
  have h_upsilon_eq : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [main_structure_spectral_character_approximation.Υ]
  have one_le_upsilon_2 : (1 : ℝ) ≤ ((E.Υ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hlo : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) ^ 2 := by
    rcases le_total E.sc.lo 1 with hl | hl
    · nlinarith
    · have hsq : E.sc.lo ^ 2 ≤ (E.P : ℝ) ^ E.υ := E.sc_lo_sq_bound
      rw [← h_upsilon_eq] at hsq
      nlinarith
  have y_pow_m_ge_one : (1 : ℝ) ≤ E.sc.Y ^ m := one_le_pow₀ (by linarith)
  have hq' : (0 : ℝ) < q' := by
    have := h_domain.1
    nlinarith
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hlo (by linarith)).trans h_domain.1
  · refine (mul_le_mul_of_nonneg_left (Real.log_le_log hq' (show (q' : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast hle)) (Nat.cast_nonneg _)).trans ?_
    exact cardinality_times_log_top_bound E hE

end modular_reduction_counting_independence

end spectral_character_approximation.main_structure_spectral_character_approximation

end
