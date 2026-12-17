module

public import Proofs.index_pair_compatibility

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem one_le_lo (E : main_structure_spectral_character_approximation L) : 1 ≤ E.sc.lo := by
  obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.beta_T_bounds
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have one_le_exp_beta : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
  have beta_in_t : 1 ≤ E.g.β * E.sc.T := by nlinarith
  exact le_trans (one_le_pow₀ beta_in_t) hlo

theorem existence_of_power_triple : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ m r : ℕ, 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
    (r : ℝ) ≤ E.Z ^ 3 → ∃ e : ℕ, E.good_norm_condition m r (E.P ^ e) ∧ E.good_norm_condition m r (E.P ^ e * E.Υ ^ 2) ∧
      E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) := by
  refine ⟨0, fun E _ m r hm witt_map_eq _ hr => ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have h_lower_bound_5_2 : (5 : ℝ) ≤ E.P := by exact_mod_cast lam_pow_bound
  have hP0 : (0 : ℝ) < E.P := by linarith
  have log_witness_bound : 1 ≤ Real.log E.P := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ (E.P : ℝ) by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have h_sq_le_2 : √E.Z ≤ E.Z := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h_sqrt_pos : 0 ≤ √E.Z := Real.sqrt_nonneg _
  have h_lo_le_one := one_le_lo E
  have ratio_eq_first_third : (E.υ : ℝ) ≤ 1 + 2 * √E.Z := by
    have h1 : (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.h_pow_le_mul_lo_sq
    have h2 := Real.log_le_log (pow_pos hP0 _) h1
    rw [Real.log_pow, Real.log_mul hP0.ne' (pow_pos (by linarith) 2).ne', Real.log_pow] at h2
    push_cast at h2
    have h3 := E.log_bound_sqrt
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ E.υ - 1 by linarith) (show (0 : ℝ) ≤ Real.log E.P - 1 by linarith)]
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈E.Z ^ 3⌉₊ := ⟨_, rfl⟩
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := by linarith
  have h_unit_valuation : E.Z ^ 3 ≤ s := by rw [hs]; exact Nat.le_ceil _
  have h_chain_le_iterate : (s : ℝ) < E.Z ^ 3 + 1 := by rw [hs]; exact Nat.ceil_lt_add_one (pow_nonneg h_z_nonneg 3)
  have h_z_le_z_cubed : E.Z ≤ E.Z ^ 3 :=
    calc E.Z = E.Z * 1 := by ring
      _ ≤ E.Z * E.Z ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) h_z_nonneg
      _ = E.Z ^ 3 := by ring
  have h_zsq_le_zcube : E.Z * E.Z ≤ E.Z ^ 3 :=
    calc E.Z * E.Z = E.Z * E.Z * 1 := by ring
      _ ≤ E.Z * E.Z * E.Z := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h_z_nonneg h_z_nonneg)
      _ = E.Z ^ 3 := by ring
  have hY : E.sc.Y ^ m ≤ (E.P : ℝ) ^ s := by
    refine (le_abs_self _).trans ?_
    rw [abs_pow]
    rcases eq_or_ne E.sc.Y 0 with h0 | h0
    · rw [h0, abs_zero, zero_pow (by omega)]
      exact (pow_pos hP0 _).le
    · have hA : 0 < |E.sc.Y| := abs_pos.2 h0
      rw [← Real.log_le_log_iff (pow_pos hA _) (pow_pos hP0 _), Real.log_pow, Real.log_pow, Real.log_abs]
      have h1 := E.h_log_bound_2
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have h2 : (m : ℝ) * Real.log E.sc.Y ≤ m * √E.Z := mul_le_mul_of_nonneg_left h1 hm0
      have h3 : (m : ℝ) * √E.Z ≤ E.Z * E.Z := mul_le_mul witt_map_eq h_sq_le_2 h_sqrt_pos h_z_nonneg
      have h4 : (s : ℝ) ≤ s * Real.log E.P := by
        nlinarith [mul_nonneg (Nat.cast_nonneg s : (0 : ℝ) ≤ s) (show (0 : ℝ) ≤ Real.log E.P - 1 by linarith)]
      linarith
  have exp_nilpotent_intertiner : s + 7 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have h_last_result : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
    have h_inj_2 : 100 ^ 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by
      have e : E.Z ^ 5 = E.Z ^ 2 * E.Z ^ 3 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h : ((s + 7 * E.υ : ℕ) : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by push_cast; linarith
    exact_mod_cast h
  have hrs : r ≤ s := by exact_mod_cast hr.trans h_unit_valuation
  have lo_sq_bound : E.Υ = E.P ^ E.υ := rfl
  have key : ∀ e', s + 2 * E.υ ≤ e' → e' + E.υ ≤ ⌈E.Z ^ 5⌉₊ → E.good_norm_condition m r (E.P ^ e') := by
    intro e' h1 h2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · have h_sc_lo_sq : ((E.Υ : ℕ) : ℝ) ^ 2 = (E.P : ℝ) ^ (2 * E.υ) := by
        rw [lo_sq_bound]
        push_cast
        rw [← pow_mul, mul_comm]
      rw [h_sc_lo_sq]
      push_cast
      calc E.sc.Y ^ m * (E.P : ℝ) ^ (2 * E.υ) ≤ (E.P : ℝ) ^ s * (E.P : ℝ) ^ (2 * E.υ) :=
            mul_le_mul_of_nonneg_right hY (by positivity)
        _ = (E.P : ℝ) ^ (s + 2 * E.υ) := by rw [pow_add]
        _ ≤ (E.P : ℝ) ^ e' := pow_le_pow_right₀ (by linarith) h1
    · rw [lo_sq_bound, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · show E.P ^ e' * E.Υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊
      rw [lo_sq_bound, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) h2
  refine ⟨s + 2 * E.υ, key (s + 2 * E.υ) le_rfl (by omega), ?_, ?_⟩
  · have e2 : E.P ^ (s + 2 * E.υ) * E.Υ ^ 2 = E.P ^ (s + 4 * E.υ) := by
      rw [lo_sq_bound, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e2]
    exact key (s + 4 * E.υ) (by omega) (by omega)
  · have bounded_rational_projection_from_linear_map : E.P ^ (s + 2 * E.υ) * E.Υ ^ 4 = E.P ^ (s + 6 * E.υ) := by
      rw [lo_sq_bound, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [bounded_rational_projection_from_linear_map]
    exact key (s + 6 * E.υ) (by omega) (by omega)

theorem good_norm_gives_coverage : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ m r q : ℕ, 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
    (r : ℝ) ≤ E.Z ^ 3 → E.good_norm_condition m r q → is_admissible_packing E.w E.sc m q := by
  refine ⟨7, fun E hE m r q _ _ _ _ hS => ?_⟩
  obtain ⟨hS1, hS2, det_diophantine⟩ := hS
  have one_point_weighted_sum_probabilistic_independence_bounds := E.lower_bound_z
  have h_z_nonneg : (0 : ℝ) ≤ E.Z := by linarith
  have lam_pow_bound : 5 ≤ E.P := E.lower_bound_on_M
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have h_lo_le_one := one_le_lo E
  have one_le_upsilon_2 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have integral_valued_implies_bounded_denominator : 1 ≤ q := by
    have h : 1 ≤ E.P ^ r * E.Υ ^ 2 :=
      Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (NeZero.ne _)))
    omega
  have h_q_le_top : q ≤ E.top := by
    rcases det_diophantine with h | h
    · exact le_trans (Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) h
    · exact h.le
  refine ⟨?_, ?_⟩
  · have lo_le_upsilon : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
      have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
        have h := E.sc_lo_sq_bound
        show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
        push_cast
        exact h
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ E.sc.lo - 1 by linarith) (show (0 : ℝ) ≤ E.sc.lo by linarith),
        mul_nonneg (show (0 : ℝ) ≤ (E.Υ : ℝ) - 1 by linarith) (show (0 : ℝ) ≤ (E.Υ : ℝ) by linarith)]
    rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      have zero_character_bounded_denominator : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      linarith
    · exact le_trans (mul_le_mul_of_nonneg_left lo_le_upsilon hnn) hS1
  · have q_ne_zero_4 : (1 : ℝ) ≤ q := by exact_mod_cast integral_valued_implies_bounded_denominator
    have h_log_inverse_eq : Real.log q ≤ ⌈E.Z  ^ 5⌉₊ * Real.log E.P := by
      have h : (q : ℝ) ≤ (E.P : ℝ)    ^ ⌈E.Z ^ 5⌉₊ := by exact_mod_cast h_q_le_top
      calc Real.log q ≤ Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) := Real.log_le_log (by linarith) h
        _ = _ := Real.log_pow _ _
    have hdP : (Fintype.card E.w.D    : ℝ) * Real.log E.P ≤ E.Z := by
      have h1 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
      have h2 := Real.log_le_log (pow_pos hP0 _) h1
      rw [Real.log_pow] at h2
      have h3 := Real.log_le_sub_one_of_pos (show 0 < E.Z by linarith)
      linarith
    have h_log_nonneg_31 : 0 ≤ Real.log E.P   := Real.log_nonneg (by linarith [show (5 : ℝ) ≤ E.P by exact_mod_cast lam_pow_bound])
    have z_pow5_nonneg : 0 ≤ E.Z ^ 5 := pow_nonneg h_z_nonneg 5
    have h_applied_6 : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one z_pow5_nonneg).le
    have hT : E.Z ^ 7 ≤ E.sc.T :=     hE.2.1
    have moller_character_formula : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have reduction_coordinate_height_dichotomy : E.Z ≤ E.Z ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h7 : 2 * E.Z ^ 6 ≤ E.Z ^     7 := by
      rw [pow_succ]
      nlinarith [pow_nonneg h_z_nonneg 6]
    calc (Fintype.card E.w.D : ℝ)     * Real.log q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
          mul_le_mul_of_nonneg_left   h_log_inverse_eq moller_character_formula
      _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card  E.w.D * Real.log E.P) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul h_applied_6 hdP (mul_nonneg moller_character_formula h_log_nonneg_31) (by linarith)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hT

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_extension_fiber_decomposition

end
