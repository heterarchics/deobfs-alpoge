module

public import Proofs.degree_truncation_shift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
open normed_smul_metric_space

variable {A : adelic_structure} {d : entropy_structure A} {C : ℝ} {k : ℕ}

structure arithmetic_configuration (d : entropy_structure A) (E : adelic_structure.bounded_matrix_family A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  degree_shifted_map : ∀ v, E.degree_shifted_map v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, norm_from_origin (E.z v).shift_by_neg_mean = n₀

variable {E : adelic_structure.bounded_matrix_family A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}

namespace arithmetic_configuration

theorem u_from (h : arithmetic_configuration d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [adelic_structure.bounded_matrix_family.u, h.degree_shifted_map]

theorem sqrt_2 (h : arithmetic_configuration d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.twisted_all_steps_in_complement (int_pair_to_rat_pair p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.valuation_eventually_max v (int_pair_to_rat_pair p) = p.1 + (v : ℕ) * p.2 := by simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.valuation_eventually_max, E.cast, h.degree_shifted_map, matrix_map_int_to_ring, int_pair_to_rat_pair]
  rw [this]
  positivity

theorem sum_bound (h : arithmetic_configuration d E ρ D₀ n₀) (hF : d.elliptic_height_decomposition C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (frobenius_composition : IsCoprime p.1 p.2) : ∑ v, A.modified_energy_functional (E.u v p) (E.ef (int_pair_to_rat_pair p)) (E.z v) ≤
      A.modified_energy_functional p.1 (E.ef (int_pair_to_rat_pair p)) (E.z 0) +
        k * (ht p * n₀ * norm_from_origin (E.ef (int_pair_to_rat_pair p)).shift_by_neg_mean + error_term_polynomial C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range frobenius_composition (h.sqrt_2 h₁ h₂) (by simp [adelic_structure.geometric_data.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.u_from 0]
  simpa [mul_add] using tail

theorem sum_equals_k_plus_one_times_D0 (h : arithmetic_configuration d E ρ D₀ n₀) : ∑ v, d.deficiency_minus_weighted_log (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.trivial_defect_eq_D, h.height]
end arithmetic_configuration

theorem ht_pair_nat_one_eq_log {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
theorem ht_one_pair_eq_log {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]

theorem max_log_diff_zero_when_m_ge_u {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))

theorem arithmetic_configuration.fin (h : arithmetic_configuration d E ρ D₀ n₀) (hF : d.elliptic_height_decomposition C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * norm_from_origin (E.ef (int_pair_to_rat_pair (u, 1))).shift_by_neg_mean ^ 2 - k * (Real.log u * n₀ * norm_from_origin (E.ef (int_pair_to_rat_pair (u, 1))).shift_by_neg_mean) +
      d.D (E.ef (int_pair_to_rat_pair (u, 1))) - (k + 1) * D₀ - (k + 1) * error_term_polynomial C (k + 1) ρ E.H ≤
    A.modified_energy_functional u (E.ef (int_pair_to_rat_pair (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.sqrt_2 h₁ one_pos)
    (by simp [adelic_structure.geometric_data.triv])).1
  have existence_of_good_assignment := h.sum_bound hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have h_weights : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [ht_pair_nat_one_eq_log (by omega)]
      exact max_log_diff_zero_when_m_ge_u (by omega) (by rw [h.u_from]; simp)
  rw [h_weights, h.sum_equals_k_plus_one_times_D0, d.trivial_defect_eq_D] at main
  rw [ht_pair_nat_one_eq_log (by omega)] at main existence_of_good_assignment
  linarith

theorem arithmetic_configuration.combine_2 (h : arithmetic_configuration d E ρ D₀ n₀) (hF : d.elliptic_height_decomposition C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * norm_from_origin (E.ef (int_pair_to_rat_pair (1, u))).shift_by_neg_mean ^ 2 - k * (Real.log u * n₀ * norm_from_origin (E.ef (int_pair_to_rat_pair (1, u))).shift_by_neg_mean) +
      d.D (E.ef (int_pair_to_rat_pair (1, u))) - (k + 1) * D₀ - (k + 1) * error_term_polynomial C (k + 1) ρ E.H ≤
    d.cross_entropy_sum (E.ef (int_pair_to_rat_pair (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.sqrt_2 one_pos h₂)
    (by simp [adelic_structure.geometric_data.triv])).2.2 0 (by rw [h.degree_shifted_map, Matrix.one_fin_two]; simp) (by simp; omega)
  have existence_of_good_assignment := h.sum_bound hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.modified_energy_functional 1 (E.ef (int_pair_to_rat_pair (1, u))) (E.z 0) = 0 := by
    simpa using adelic_structure.adelic_pairing_bound one_ne_zero (E.ef (int_pair_to_rat_pair (1, u))) (E.z 0)
  have h_weights : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v frame_derivative_formula => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 frame_derivative_formula).2 (Fin.ext e)
        omega
      rw [ht_one_pair_eq_log (by omega)]
      exact max_log_diff_zero_when_m_ge_u (by omega) (by rw [h.u_from]; nlinarith)
  rw [h_weights, h.sum_equals_k_plus_one_times_D0, d.trivial_defect_eq_D] at main
  rw [ht_one_pair_eq_log (by omega)] at main existence_of_good_assignment
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main existence_of_good_assignment
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
