module

public import Proofs.weighted_integral_cone

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

theorem bound_via_family_lifts (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (X : ∀ α, saturation_set → ZMod (q α))
    (hX : proper_analytic_action_data fun ω α => X α ω) : p_adic_norm_formula (w.multi_sieve_apply J X) ≤ 2 * √sc.T * Fintype.card σ := by
  have hz : ∀ l : List σ, (l.map fun _ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.foldr_cons, ih]; exact midpoint_zero_left _
  have h0 : span_of_finset_pairwise Finset.univ (fun _ : σ => (0 : w.A.M.F)) = 0 := by
    unfold span_of_finset_pairwise
    exact hz _
  have hU : ∀ α, proper_analytic_action_data (X α) := fun α => ((indep_pi_iff.mp hX).1 α)
  have hlip := dist_weighted_avg_le_sum_dist Finset.univ (fun α => (J α).Y (X α)) (fun _ => (0 : w.A.M.F))
  rw [h0] at hlip
  have hle : ∀ α ∈ Finset.univ, dist ((J α).Y (X α)) 0 ≤ 2 * √sc.T := fun α _ => main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w (J α) (hU α)
  calc p_adic_norm_formula (w.multi_sieve_apply J X) = dist (span_of_finset_pairwise Finset.univ fun α => (J α).Y (X α)) 0 := rfl
    _ ≤ ∑ α, dist ((J α).Y (X α)) 0 := hlip
    _ ≤ ∑ _α : σ, 2 * √sc.T := Finset.sum_le_sum hle
    _ = 2 * √sc.T * Fintype.card σ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem analytic_inequality_main_field_galois_approximation {T N k z ε β ζ minkowski_construction δ : ℝ} (hT : 100 ≤ T) (from_membership : 1 ≤ k) (hk : k ≤ T)
    (norm_nonneg_z : 0 ≤ z) (hz : z ≤ T) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hN : T ^ 9 ≤ N) (hβ : N ≤ β)
    (zeta_nonneg : 0 ≤ ζ) (hζ : ζ ≤ 2 * √T * k) (hs0 : 0 ≤ minkowski_construction) (hδ : δ = 1 / (N * T ^ 5)) :
    N * k * β / (2 * T) + N * (ε * √k) * (10 * min minkowski_construction (β * T) * √(k * z)) +
        (√N * (ζ + ε * √k) + 16 * N ^ 2 * δ) * (10 * min minkowski_construction (β * T) * √(k * z)) ≤
      N * k * (β / T + 100 * ε * minkowski_construction * √z) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx_3 : 1 ≤ T := by linarith
  have transition_matrix_existence : 0 ≤ k := by linarith
  have h_t_sq_ge_9 : 1 ≤ T ^ 9 := one_le_pow₀ analytic_approx_3
  have hN1 : 1 ≤ N := le_trans h_t_sq_ge_9 hN
  have valuation_bound_submodule_2 : 0 < N := by linarith
  have beta_ne_zero : 0 < β := by linarith
  have beta_in_t : 0 ≤ β * T := by positivity
  set m := min minkowski_construction (β * T) with hm
  have hm0 : 0 ≤ m := le_min hs0 beta_in_t
  have hm1 : m ≤ minkowski_construction := min_le_left _ _
  have exponential_inverse_for_level_two : m ≤ β * T := min_le_right _ _
  have sqrt_mul_split : √(k * z) = √k * √z := Real.sqrt_mul transition_matrix_existence z
  have submodule_base_change : √k * √k = k := Real.mul_self_sqrt transition_matrix_existence
  have h_sqrt_bound : √(k * z) ≤ T := by
    rw [show T = √(T ^ 2) from (Real.sqrt_sq valuation_subring_integral.le).symm]
    apply Real.sqrt_le_sqrt
    calc k * z ≤ T * T := mul_le_mul hk hz norm_nonneg_z valuation_subring_integral.le
      _ = T ^ 2 := by ring
  have sqrt_sq_eq_2 : √N * √N = N := Real.mul_self_sqrt valuation_bound_submodule_2.le
  have h_sqrt_nonneg_6 : 0 ≤ √N := Real.sqrt_nonneg N
  have h_size_bound_7 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  have h_sqrt_le_n : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := sqrt_sq_eq_2
  have t_positive : 0 ≤ √T := Real.sqrt_nonneg T
  have h_bounded_dependence_4 : 0 ≤ √z := Real.sqrt_nonneg z
  have h_sqrt_nonneg_7 : 0 ≤ √k := Real.sqrt_nonneg k
  have h_sqrt_nonneg_3 : 0 ≤ √(k * z) := Real.sqrt_nonneg _
  have eval_sum_result : 10 * m * √(k * z) ≤ 10 * (β * T) * T := by
    calc 10 * m * √(k * z) = 10 * (m * √(k * z)) := by ring
      _ ≤ 10 * ((β * T) * T) := by gcongr
      _ = 10 * (β * T) * T := by ring
  have h_witness_71 : 0 ≤ 10 * m * √(k * z) := by positivity
  have h_indep_family_2 : 10000 ≤ T ^ 2 := by nlinarith
  have h_det_norm_lower_bound : 80 * √T * T ^ 3 ≤ √N := by
    rw [Real.le_sqrt (by positivity) valuation_bound_submodule_2.le]
    have hsq : (√T) ^ 2 = T := Real.sq_sqrt valuation_subring_integral.le
    have h7 : (80 * √T * T ^ 3) ^ 2 = 6400 * T ^ 7 := by
      calc (80 * √T * T ^ 3) ^ 2 = 6400 * (√T) ^ 2 * T ^ 6 := by ring
        _ = 6400 * T ^ 7 := by rw [hsq]; ring
    rw [h7]
    have reduction_coordinate_height_dichotomy : 6400 * T ^ 7 ≤ T ^ 9 := by
      calc 6400 * T ^ 7 ≤ T ^ 2 * T ^ 7 := by gcongr; linarith
        _ = T ^ 9 := by ring
    linarith
  have hA : N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * minkowski_construction * √z := by
    rw [sqrt_mul_split]
    have e : N * (ε * √k) * (10 * m * (√k * √z)) = 10 * N * (√k * √k) * ε * m * √z := by ring
    rw [e, submodule_base_change]
    gcongr
  have hB : √N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * minkowski_construction * √z := by
    rw [sqrt_mul_split]
    have e : √N * (ε * √k) * (10 * m * (√k * √z)) = 10 * √N * (√k * √k) * ε * m * √z := by ring
    rw [e, submodule_base_change]
    gcongr
  have hC : √N * ζ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    have h1 : √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by
      calc √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * m * √(k * z)) := by gcongr
        _ ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by gcongr
    have h2 : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) ≤ N * k * β := by
      have e : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) = (80 * √T * T ^ 3) * √N * (k * β) := by ring
      rw [e]
      have diophantine_approximation_property_holds_integral_extension_automorphism : 0 ≤ k * β := by positivity
      calc (80 * √T * T ^ 3) * √N * (k * β) ≤ √N * √N * (k * β) := by gcongr
        _ = N * k * β := by rw [sqrt_sq_eq_2]; ring
    rw [le_div_iff₀ (by positivity)]
    calc √N * ζ * (10 * m * √(k * z)) * (4 * T)
        ≤ √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ N * k * β := h2
  have hD : 16 * N ^ 2 * δ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    rw [hδ]
    have field_descent_to_polynomial : 0 < T ^ 5 := by positivity
    have e1 : 16 * N ^ 2 * (1 / (N * T ^ 5)) = 16 * N / T ^ 5 := by field_simp <;> ring
    rw [e1]
    have h3 : 16 * N / T ^ 5 * (10 * m * √(k * z)) ≤ 16 * N / T ^ 5 * (10 * (β * T) * T) :=
      mul_le_mul_of_nonneg_left eval_sum_result (by positivity)
    have h4 : 16 * N / T ^ 5 * (10 * (β * T) * T) ≤ N * k * β / (4 * T) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ field_descent_to_polynomial (by positivity)]
      have h_length_bound_4 : T ^ 2 ≤ k * T ^ 2 := le_mul_of_one_le_left (by positivity) from_membership
      have iterated_tower_bounds_3 : 640 ≤ k * T ^ 2 := by linarith
      have h_sc_reaches : 0 ≤ N * β * T ^ 3 := by positivity
      calc 16 * N * (10 * (β * T) * T) * (4 * T) = 640 * (N * β * T ^ 3) := by ring
        _ ≤ (k * T ^ 2) * (N * β * T ^ 3) := mul_le_mul_of_nonneg_right iterated_tower_bounds_3 h_sc_reaches
        _ = N * k * β * T ^ 5 := by ring
    linarith
  have hsplit : (√N * (ζ + ε * √k) + 16 * N ^ 2 * δ) * (10 * m * √(k * z)) =
      √N * (ε * √k) * (10 * m * √(k * z)) + √N * ζ * (10 * m * √(k * z)) +
        16 * N ^ 2 * δ * (10 * m * √(k * z)) := by ring
  rw [hsplit]
  have hfin : N * k * β / (2 * T) + N * k * β / (4 * T) + N * k * β / (4 * T) = N * k * β / T := by
    field_simp <;> ring
  have hrhs : N * k * (β / T + 100 * ε * minkowski_construction * √z) = N * k * β / T + 100 * N * k * ε * minkowski_construction * √z := by
    ring
  have h_pow_le_pow_30 : 0 ≤ 10 * N * k * ε * minkowski_construction * √z := by positivity
  rw [hrhs]
  linarith

theorem polynomial_growth_bounds_2 {N R T β G k ε δ : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hT : 100 ≤ T)
    (h_beta_in_g : Real.exp 1 ≤ β * G) (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hδ : δ = 1 / (N * T ^ 5)) :
    2 * (N * (R + 2)) ≤ (N * R * T) ^ 12 ∧
      N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤ (N * R * T) ^ 12 ∧
      N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤ (N * R * T * Real.log (β * G)) ^ 12 ∧
      √N * (ε * √k) + 4 * N * δ ≤ 2 * (ε + 1 / T) * √(k * N) := by
  have valuation_subring_integral : 0 < T := by linarith
  have valuation_bound_submodule_2 : 0 < N := by linarith
  have r_nonneg : 0 < R := by linarith
  have hx1 : 1 ≤ N * R * T := by
    have : 1 * 1 * 1 ≤ N * R * T := by gcongr; linarith
    linarith
  have hx0 : 0 < N * R * T := by linarith
  have hS : N * (R + 2) ≤ 3 * (N * R) := by nlinarith
  have hS0 : 0 < N * (R + 2) := by positivity
  have h_delta_nonneg_3 : 0 < δ := by rw [hδ]; positivity
  have h_val_pow_lt_one : N * R * T ≤ (N * R * T) ^ 12 := le_self_pow₀ hx1 (by norm_num)
  have h_ratio_in_oval : 2 * (N * (R + 2)) / δ = 2 * (N * (R + 2)) * (N * T ^ 5) := by
    rw [hδ]; field_simp
  have nonvanishing_log_representation : Real.log (2 * (N * (R + 2)) / δ) ≤ 2 * (N * (R + 2)) * (N * T ^ 5) := by
    rw [h_ratio_in_oval]
    have hpos : 0 < 2 * (N * (R + 2)) * (N * T ^ 5) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hk_node_component : N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) ≤
      36000 * (N ^ 4 * R ^ 2 * T ^ 5) := by
    have hc : 0 ≤ N * 2000 * (N * (R + 2)) := by positivity
    calc N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)
        ≤ N * 2000 * (N * (R + 2)) * (2 * (N * (R + 2)) * (N * T ^ 5)) :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation hc
      _ = 4000 * N ^ 2 * T ^ 5 * (N * (R + 2)) ^ 2 := by ring
      _ ≤ 4000 * N ^ 2 * T ^ 5 * (3 * (N * R)) ^ 2 := by gcongr
      _ = 36000 * (N ^ 4 * R ^ 2 * T ^ 5) := by ring
  have h_det_norm_lower_bound : 36000 * (N ^ 4 * R ^ 2 * T ^ 5) ≤ (N * R * T) ^ 12 := by
    have ideal_power_membership : N ^ 4 ≤ N ^ 12 := pow_le_pow_right₀ hN (by norm_num)
    have valuation_compat : R ^ 2 ≤ R ^ 12 := pow_le_pow_right₀ hR (by norm_num)
    have aw_sq_bound : 36000 ≤ T ^ 7 := by
      have : (100 : ℝ) ^ 7 ≤ T ^ 7 := by gcongr
      norm_num at this ⊢; linarith
    have h_reduction_bound : N ^ 4 * R ^ 2 * T ^ 5 ≤ N ^ 12 * R ^ 12 * T ^ 5 :=
      mul_le_mul_of_nonneg_right (mul_le_mul ideal_power_membership valuation_compat (by positivity) (by positivity)) (by positivity)
    calc 36000 * (N ^ 4 * R ^ 2 * T ^ 5) ≤ T ^ 7 * (N ^ 4 * R ^ 2 * T ^ 5) :=
          mul_le_mul_of_nonneg_right aw_sq_bound (by positivity)
      _ ≤ T ^ 7 * (N ^ 12 * R ^ 12 * T ^ 5) := mul_le_mul_of_nonneg_left h_reduction_bound (by positivity)
      _ = (N * R * T) ^ 12 := by ring
  have hL : 1 ≤ Real.log (β * G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) h_beta_in_g)]
    exact h_beta_in_g
  have hxL : (N * R * T) ^ 12 ≤ (N * R * T * Real.log (β * G)) ^ 12 :=
    pow_le_pow_left₀ hx0.le (le_mul_of_one_le_right hx0.le hL) 12
  refine ⟨?_, le_trans hk_node_component h_det_norm_lower_bound, le_trans hk_node_component (le_trans h_det_norm_lower_bound hxL), ?_⟩
  · nlinarith
  ·
    have transition_matrix_existence : 0 ≤ k := by linarith
    have hsq : √N * √k = √(k * N) := by rw [mul_comm, ← Real.sqrt_mul transition_matrix_existence]
    have one_le_card_mul : 1 ≤ √(k * N) := by
      rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
      apply Real.sqrt_le_sqrt
      nlinarith
    have h4 : 4 * N * δ = 4 / T ^ 5 := by rw [hδ]; field_simp
    have field_descent_to_polynomial : 4 / T ^ 5 ≤ 2 / T := by
      rw [div_le_div_iff₀ (by positivity) valuation_subring_integral]
      have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
      nlinarith
    have h_ramsey_bound : 2 / T ≤ 2 * (1 / T) * √(k * N) := by
      have : 0 ≤ 2 * (1 / T) := by positivity
      calc 2 / T = 2 * (1 / T) * 1 := by ring
        _ ≤ 2 * (1 / T) * √(k * N) := by gcongr
    have h_eps_bound_4 : ε * √(k * N) ≤ 2 * ε * √(k * N) := by
      have : 0 ≤ ε * √(k * N) := by positivity
      linarith
    calc √N * (ε * √k) + 4 * N * δ = ε * (√N * √k) + 4 * N * δ := by ring
      _ = ε * √(k * N) + 4 / T ^ 5 := by rw [hsq, h4]
      _ ≤ 2 * ε * √(k * N) + 2 * (1 / T) * √(k * N) := by linarith
      _ = 2 * (ε + 1 / T) * √(k * N) := by ring

end additive_combinatorics_sieve
