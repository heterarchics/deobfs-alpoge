import Proofs.diophantine_height_bounds_4
import Proofs.height_house_sum_bounds
import Proofs.homogeneous_poly_nonvanishing
import Proofs.homogeneous_degree_poly
import Proofs.truncation_degree_bounds
import Proofs.hilbert_irreducibility_bound
import Proofs.height_inequalities
import Proofs.height_function_bounds

noncomputable section
namespace bounded_height_framework.diophantine_height_bounds
open D E

section measure_minkowski_constructions
variable {F : Type} [Field F] [NumberField F]

private theorem ht_nonneg_height_degree_bounds_3 (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_one_height_bound_algebraic_independence : diophantine_approximation_height_bounds.ht (1 : F) = 0 := by
  rw [diophantine_approximation_height_bounds.ht, Height.logHeight₁_one, zero_div]

private theorem height_nat_le_n_height_bound_transcendence (n : ℕ) : diophantine_approximation_height_bounds.ht (n : F) ≤ n := by
  have h := approximation_condition_weighted_triple_approximation.height_add_nat_le (0 : F) n
  have h0 : diophantine_approximation_height_bounds.ht (0 : F) = 0 := by rw [diophantine_approximation_height_bounds.ht, Height.logHeight₁_zero, zero_div]
  rw [zero_add, h0, zero_add] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem degree_C_le_height {σ : Type} (c : F) : height_of_mv_polynomial (MvPolynomial.C c : MvPolynomial σ F) ≤ diophantine_approximation_height_bounds.ht c := by
  classical
  unfold height_of_mv_polynomial
  by_cases hc : c = 0
  · subst hc
    simp [ht_nonneg_height_degree_bounds_3]
  · simp [MvPolynomial.support_C, hc]

private theorem degree_nonneg_diophantine_height_bounds_3 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ height_of_mv_polynomial P :=
  Finset.sum_nonneg fun _ _ => ht_nonneg_height_degree_bounds_3 _

end measure_minkowski_constructions

theorem divisibility_of_hundred_times_shifted_sixth_power : D.mv_polynomial_height_bound_condition (fun N => 100 * (N + 1) ^ 6) := by
  intro N F _ _ hN G hS
  have h_min_spec : G ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hS.2 (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
    simp at hi
  obtain ⟨u, v, hu, frame_derivative_formula, hc⟩ := coordinate_ring_property.exists_eval_ne_zero_charZero hS.1 h_min_spec
  obtain ⟨j, hj, hR⟩ := coordinate_ring_property.hilbert_irreducibility_degree_bound_root_height_and_homogeneous_degree hN hS hc
  have hH := coordinate_ring_property.height_bound_substitution (F := F) hS.1 hu frame_derivative_formula
  have hA := degree_nonneg_diophantine_height_bounds_3 G
  set A := height_of_mv_polynomial G with ha_def_2
  set Q : ℝ := ((N : ℝ) + 1) ^ 6 with q_zero_eq
  have h_q_plus_one_bound : (1 : ℝ) ≤ Q := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have card_lower_bound_3 : ((N : ℝ) + 1) ^ 2 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have h_quotient_prop : ((N : ℝ) + 1) ^ 3 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have bounded_section_degree : 0 ≤ Q * A := mul_nonneg (by linarith) hA
  refine ⟨coordinate_ring_property.normalized_aeval G u v, 1, j, MvPolynomial.C ((j : F) ^ 2),
    ⟨le_rfl, by omega, coordinate_ring_property.homogeneous_poly_degree_divisibility hS.1 hc, MvPolynomial.isHomogeneous_C _ _,
      coordinate_ring_property.irreducible_after_lift_coordinate_change hS hc, hR⟩, ?_, ?_⟩
  · have hj1 : (j : ℝ) ≤ 2 * Q := by
      have : j ≤ 2 * (N + 1) ^ 6 :=
        hj.trans (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (Nat.le_succ N) 3).trans
          (Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num))))
      rw [q_zero_eq]
      exact_mod_cast this
    have hj2 : ((j ^ 2 : ℕ) : ℝ) ≤ 4 * Q := by
      have : j ^ 2 ≤ 4 * (N + 1) ^ 6 := by
        calc j ^ 2 ≤ (2 * N ^ 3) ^ 2 := Nat.pow_le_pow_left hj 2
          _ = 4 * N ^ 6 := by ring
          _ ≤ 4 * (N + 1) ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ N) 6)
      rw [q_zero_eq]
      exact_mod_cast this
    have h3 := height_nat_le_n_height_bound_transcendence (F := F) j
    have h4 : height_of_mv_polynomial (MvPolynomial.C ((j : F) ^ 2) : analytic_growth_bounds F) ≤ ((j ^ 2 : ℕ) : ℝ) := by
      refine (degree_C_le_height _).trans ?_
      have := height_nat_le_n_height_bound_transcendence (F := F) (j ^ 2)
      rwa [Nat.cast_pow] at this
    rw [height_one_height_bound_algebraic_independence]
    push_cast
    nlinarith
  · intro P _ hPG i k hi
    push_cast
    rcases coordinate_ring_property.height_ratio_bound_main hS.1 hu frame_derivative_formula hc hPG hi with h | ⟨s, t, hst, h⟩
    · left
      nlinarith
    · right
      refine ⟨s, t, hst, ?_⟩
      have hT := ht_nonneg_height_degree_bounds_3 t
      have h5 : 3 * ((N : ℝ) + 1) ^ 3 * (1 + diophantine_approximation_height_bounds.ht t) ≤ 3 * Q * (1 + diophantine_approximation_height_bounds.ht t) := by
        gcongr
      have pair_second_component : 0 ≤ Q * diophantine_approximation_height_bounds.ht t := mul_nonneg (by linarith) hT
      nlinarith

end bounded_height_framework.diophantine_height_bounds
