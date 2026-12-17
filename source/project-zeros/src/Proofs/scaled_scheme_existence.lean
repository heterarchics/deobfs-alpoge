module

public import Proofs.admissibility_rescaling
public import Proofs.admissible_witness_existence
public import Proofs.sieve_constant_bounds
public import Proofs.smooth_number_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.smooth_number_approximation.scaled_scheme_construction

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def reduce_scale (sc : sieve_parameter_context) (k : ℕ) (hG : 4 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_34 := sc.log_bound_34.trans (by linarith [sc.sc_T_lower_bound])
  sc_T_lower_bound := by linarith [sc.sc_T_lower_bound]
  t_upper_bound := hG
  chain_edge_lengths_positive := by have := sc.sc_T_lower_bound; positivity
  linear_log_cubic_bound := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.sc_T_lower_bound]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  tau_positive_2 := sc.tau_positive_2
  tau_le_bound_2 := by
    have hT : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
    refine sc.tau_le_bound_2.trans (pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  scale_bound := by
    have he0 := sc.chain_edge_lengths_positive
    have h_min_spec : 0 ≤ sc.G := by linarith [sc.t_upper_bound, sc.sc_T_lower_bound]
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by have := sc.sc_T_lower_bound; positivity
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 20) sc.scale_bound
    exact div_le_div_of_nonneg_left h_min_spec he0 (by linarith)

theorem lift_junction_with (hS : uniform_nonempty_property) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (s : sieve_parameter_context) (g : Parameters) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      diophantine_approximation_triple c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 → ∀ J : w.field_sieve_data s Q a,
        ∃ (hG : 4 * s.T ≤ s.G) (he : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹),
          (∃ J' : w.field_sieve_data (reduce_scale s k hG he) Q a, J'.Y = J.Y) ∧
          ∃ (Q₂ : ℕ) (_ : NeZero Q₂), 4 * (Q : ℝ) ≤ s.τ * Q₂ ∧ Real.log Q₂ ≤ 2 * s.T ∧
            Nonempty (w.field_sieve_data (reduce_scale s k hG he) Q₂ a) := by
  obtain ⟨cH, hH⟩ := existence_of_bound_c_for hS
  refine ⟨2 * cH * (2 * k + 3) + 4 * k + 40, ?_⟩
  intro w s g q₀ l L m a q _ h_set_eq_singleton Q _ hQ h_log_eq J
  set C := 2 * cH * (2 * k + 3) + 4 * k + 40 with hC
  obtain ⟨⟨⟨he, term_dkpmwk⟩, hW⟩, hG, -, -, -, -, -, -, -, hon, -, -, -⟩ := h_set_eq_singleton
  have hT := s.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ s.T := by linarith
  have valuation_subring_integral : 0 < s.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have beta_in_t : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ analytic_approx
  have pow_le_pow_scaled : s.T ≤ g.β * s.T := le_mul_of_one_le_left valuation_subring_integral.le hβ
  have h_dim_formula_bound : 4 * s.T ≤ s.T ^ 2 := by nlinarith
  have a_pow_n_minus_one_bound : ∀ j : ℕ, (4 * s.T) ^ j ≤ s.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) h_dim_formula_bound j
  have h_implication : 4 * s.T ≤ s.G := by
    calc 4 * s.T ≤ s.T ^ 2 := h_dim_formula_bound
      _ ≤ (g.β * s.T) ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le pow_le_pow_scaled 2
      _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ beta_in_t (by omega)
      _ ≤ s.G := hG
  have hA : 4 * (4 * s.T) ^ (k + 1) ≤ s.T ^ C := by
    calc 4 * (4 * s.T) ^ (k + 1) ≤ s.T * s.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (a_pow_n_minus_one_bound _) (by positivity) valuation_subring_integral.le
      _ = s.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ s.T ^ C := pow_le_pow_right₀ analytic_approx (by omega)
  have hpos : 0 < 4 * (4 * s.T) ^ (k + 1) := by positivity
  have h_component_weight_3 : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹ := by
    have h1 : (s.T ^ C)⁻¹ ≤ (4 * (4 * s.T) ^ (k + 1))⁻¹ := inv_anti₀ hpos hA
    have h2 : 4 * (4 * (4 * s.T) ^ (k + 1))⁻¹ = ((4 * s.T) ^ (k + 1))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_mul]
    linarith
  refine ⟨h_implication, h_component_weight_3, ?_, ?_⟩
  · exact additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w J (sc' := reduce_scale s k h_implication h_component_weight_3) rfl rfl rfl rfl (by show s.T ≤ 4 * s.T; linarith)
      (by show s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹; linarith [s.chain_edge_lengths_positive]) le_rfl le_rfl J.hat
  have range_bdd_above : (2 * (k + 1) + 1) * cH ≤ C := by
    have e1 : (2 * (k + 1) + 1) * cH = cH * (2 * k + 3) := by ring
    have e2 : 2 * cH * (2 * k + 3) = 2 * (cH * (2 * k + 3)) := by ring
    rw [e1, hC, e2]
    generalize cH * (2 * k + 3) = x
    omega
  have degree_upper_bound_2 : 2 * ((k + 1) * cH) ≤ C := by
    have eval_rename_sum_inr_eq_aeval_map : 2 * ((k + 1) * cH) + cH = (2 * (k + 1) + 1) * cH := by ring
    omega
  have is_homogeneous : (C : ℝ) * Real.log (g.β * s.T) ≤ s.T := by
    have pow_beta_s_pos : 0 < (g.β * s.T) ^ C := pow_pos (by linarith) C
    have h1 : Real.log ((g.β * s.T) ^ C) ≤ Real.log s.Y :=
      Real.log_le_log pow_beta_s_pos (hW.2.2.2.1.trans s.lo_bounded_by_Y)
    rw [Real.log_pow] at h1
    linarith [s.log_Y_leq_T]
  have h_lam_nonneg : 0 ≤ Real.log (g.β * s.T) := Real.log_nonneg beta_in_t
  have log_beta_bound : Real.log g.β ≤ Real.log (g.β * s.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) analytic_approx)
  have h_log_nonneg_64 : 0 ≤ Real.log g.β := Real.log_nonneg hβ
  have galois_ring_nonneg : (20 : ℝ) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 20 ≤ C by omega)) h_lam_nonneg
  have h_charpoly_eval : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; push_cast; linarith) h_lam_nonneg
  have valuation_bound_9 : 4 * s.T ≤ (4 * s.T) ^ (k + 1) := le_self_pow₀ (by linarith) (by omega)
  have height_log_bound : Real.log (4 * s.T) ≤ 2 * Real.log (g.β * s.T) := by
    calc Real.log (4 * s.T) ≤ Real.log (s.T ^ 2) := Real.log_le_log (by positivity) h_dim_formula_bound
      _ = 2 * Real.log s.T := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.log (g.β * s.T) := by linarith [Real.log_le_log valuation_subring_integral pow_le_pow_scaled]
  have h_log_bound_114 : Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (g.β * s.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  set gram_determinant_properties : ℝ := 4 * Q * g.β with hM1
  set M2 : ℝ := s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH with hM2
  have good_point_ge_one : 1 ≤ gram_determinant_properties := by rw [hM1]; nlinarith
  have log_bound_37 : Real.log gram_determinant_properties ≤ 3 * s.T / 2 := by
    rw [hM1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 4 ≤ 3 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    linarith
  have h_log_m2_bound : Real.log M2 ≤ 3 * s.T / 2 := by
    have log_height_nonneg : 0 < s.Y := by linarith [s.Y_lower_bound_seven]
    rw [hM2, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (cH : ℝ) * ((2 * k + 3) * Real.log (g.β * s.T)) :=
      mul_le_mul_of_nonneg_left h_log_bound_114 (Nat.cast_nonneg _)
    have h2 := s.log_bound_34
    nlinarith
  set M : ℝ := max gram_determinant_properties M2 with hM
  have m_ge_one_2 : 1 ≤ M := good_point_ge_one.trans (le_max_left _ _)
  have h_log_nonneg_16 : Real.log M ≤ 3 * s.T / 2 := by
    rcases le_total gram_determinant_properties M2 with h | h
    · rw [hM, max_eq_right h]; exact h_log_m2_bound
    · rw [hM, max_eq_left h]; exact log_bound_37
  have quadratic_form_bound_2 : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  haveI : NeZero ⌈M⌉₊ := ⟨quadratic_form_bound_2.ne'⟩
  have le_ceil_3 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_ceil_le_two_m : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_log_split : Real.log (⌈M⌉₊ : ℝ) ≤ 2 * s.T := by
    have h1 := Real.log_le_log (by positivity) h_ceil_le_two_m
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith
  refine ⟨⌈M⌉₊, inferInstance, ?_, h_log_split, ?_⟩
  · have h1 : gram_determinant_properties ≤ (⌈M⌉₊ : ℝ) := (le_max_left _ _).trans le_ceil_3
    have h_tau_fixed_2 : 1 ≤ s.τ * g.β := by
      have := mul_le_mul_of_nonneg_right term_dkpmwk (by linarith : (0 : ℝ) ≤ g.β)
      rwa [inv_mul_cancel₀ (by linarith)] at this
    calc 4 * (Q : ℝ) ≤ 4 * Q * (s.τ * g.β) := le_mul_of_one_le_right (by positivity) h_tau_fixed_2
      _ = s.τ * gram_determinant_properties := by rw [hM1]; ring
      _ ≤ s.τ * ⌈M⌉₊ := mul_le_mul_of_nonneg_left h1 s.tau_positive_2.le
  · have house_pow_le_pow_house : ((4 * s.T) ^ (k + 1)) ^ cH ≤ s.T ^ C := by
      rw [← pow_mul]; exact (a_pow_n_minus_one_bound _).trans (pow_le_pow_right₀ analytic_approx degree_upper_bound_2)
    have hb : (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (g.β * s.T) ^ C := by
      calc (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ ((g.β * s.T) ^ (2 * (k + 1) + 1)) ^ cH := by
            apply pow_le_pow_left₀ (by positivity)
            calc g.β * (4 * s.T) ^ (k + 1) ≤ g.β * s.T ^ (2 * (k + 1)) :=
                  mul_le_mul_of_nonneg_left (a_pow_n_minus_one_bound _) (by linarith)
              _ ≤ g.β ^ (2 * (k + 1) + 1) * s.T ^ (2 * (k + 1) + 1) :=
                  mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ analytic_approx (by omega)) (by positivity)
                    (by positivity)
              _ = (g.β * s.T) ^ (2 * (k + 1) + 1) := (mul_pow _ _ _).symm
        _ = (g.β * s.T) ^ ((2 * (k + 1) + 1) * cH) := by rw [← pow_mul]
        _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ beta_in_t range_bdd_above
    have he1 : s.e ≤ 1 := s.linear_log_cubic_bound.trans (by rw [div_le_one valuation_subring_integral]; exact analytic_approx)
    have hτ : s.τ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := by
      have h1 : s.e / s.T ≤ s.e := div_le_self s.chain_edge_lengths_positive.le analytic_approx
      have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
        pow_le_of_le_one (div_nonneg s.chain_edge_lengths_positive.le valuation_subring_integral.le) (h1.trans he1) (by norm_num)
      have h3 : (s.T ^ C)⁻¹ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) house_pow_le_pow_house
      exact s.tau_le_bound_2.trans (h2.trans (h1.trans (he.trans h3)))
    have exp_nilpotent_intertiner : (⌈M⌉₊ : ℝ) ≤ Real.exp (4 * s.T) := by
      rw [← Real.exp_log (by exact_mod_cast quadratic_form_bound_2 : (0 : ℝ) < ⌈M⌉₊)]
      exact Real.exp_le_exp.2 (by linarith)
    have hQb : s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans le_ceil_3
    have h_extra_27 : integral_section_main cH s g ((4 * s.T) ^ (k + 1)) :=
      weight_preservation_under_threshold hW ((by linarith : s.T ≤ 4 * s.T).trans valuation_bound_9) house_pow_le_pow_house hb
    exact hH w (reduce_scale s k h_implication h_component_weight_3) g ((4 * s.T) ^ (k + 1)) valuation_bound_9 le_rfl h_extra_27 (hb.trans hG) hτ term_dkpmwk a ⌈M⌉₊
      J.iterative_join hon J.le_one hQb exp_nilpotent_intertiner

end spectral_character_approximation.smooth_number_approximation.scaled_scheme_construction
