import Proofs.number_field_height_bound_4
import Proofs.degree_bound_height_descent
import Proofs.bounded_growth_minkowski
import Proofs.height_bound_transcendence_2

namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open algebraic_number_theory_minkowski height_bound_transcendence
open D (coarse_degree_bound bound_intermediate spectral_decomposition_core)

theorem polynomial_degree_bounds_in_s {a N s : ℕ} (hs : a + N + 2 = s) (h : 16 ≤ s) : coarse_degree_bound a N ≤ s ^ 8 ∧ homogenized_bivariate_polynomial a N + 1 ≤ s ^ 15 ∧
    poly_bound_64_times_pow8 a N + 1 ≤ s ^ 10 ∧ sum_of_two_pow24_bounds a N + poly_bound_pow16 a N + 1 ≤ s ^ 25 := by
  have ha : a ≤ s := by omega
  have hN : N + 1 ≤ s := by omega
  have hN' : N ≤ s := by omega
  have up : ∀ {i j : ℕ}, i ≤ j → s ^ i ≤ s ^ j := Nat.pow_le_pow_right (by omega)
  have one : ∀ i j, i + 1 = j → 16 * s ^ i ≤ s ^ j := fun i j e => by
    rw [← e, pow_succ']; exact Nat.mul_le_mul_right _ h
  have p0 : ∀ i, 1 ≤ s ^ i := fun i => Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : coarse_degree_bound a N ≤ 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 := by
      unfold coarse_degree_bound bound_intermediate spectral_decomposition_core
      gcongr
      omega
    have e : 8 * s * s ^ 2 * (s * s + 2) + 2 * s * s + 100 * s ^ 2 * s ^ 4 + 5 =
      8 * s ^ 5 + 16 * s ^ 3 + 2 * s ^ 2 + 100 * s ^ 6 + 5 := by ring
    have := @up 5 6 (by omega); have := @up 3 6 (by omega); have := @up 2 6 (by omega)
    have := one 6 7 rfl; have := one 7 8 rfl; have := p0 6
    omega
  · have h1 : homogenized_bivariate_polynomial a N ≤ (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) := by
      unfold homogenized_bivariate_polynomial hilbert_polynomial_base
      rw [hs, add_assoc (a * N)]
      gcongr
    have e : (2 * s ^ 2 * (s * s + s) + 1) * (64 * s ^ 8) = 128 * s ^ 12 + 128 * s ^ 11 + 64 * s ^ 8 := by ring
    have := @up 11 12 (by omega); have := @up 8 12 (by omega)
    have := one 12 13 rfl; have := one 13 14 rfl; have := one 14 15 rfl; have := p0 12
    omega
  · unfold poly_bound_64_times_pow8
    rw [hs]
    have := one 8 9 rfl; have := one 9 10 rfl; have := p0 8
    omega
  · unfold sum_of_two_pow24_bounds poly_bound_pow24_a poly_bound_pow24_b poly_bound_pow16
    rw [hs]
    have := @up 16 24 (by omega); have := one 24 25 rfl; have := p0 24
    omega

theorem growth_bound_square {δ N B g : ℕ} (hδ : 2 ≤ δ) (hN : N ≤ δ) (hB : B ≤ coarse_degree_bound (28 * δ ^ 9) N ^ g) :
    combined_degree_parameter homogenized_bivariate_polynomial poly_bound_64_times_pow8 sum_of_two_pow24_bounds poly_bound_pow16 (fun _ => B) (28 * δ ^ 9) N ≤ δ ^ (14 * (59 + 8 * g)) := by
  have h_sub_ne_zero : 2 ^ 8 * δ ≤ δ ^ 9 := by rw [pow_succ δ 8]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 8)
  have one_minus_s_sq : 2 ^ 5 * δ ^ 9 ≤ δ ^ 14 := by
    rw [show δ ^ 14 = δ ^ 5 * δ ^ 9 by ring]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hδ 5)
  obtain ⟨s, hs⟩ : ∃ s, 28 * δ ^ 9 + N + 2 = s := ⟨_, rfl⟩
  have pow_k_eq_16 : 16 ≤ s := by omega
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := polynomial_degree_bounds_in_s hs pow_k_eq_16
  have shifted_cl_index : B + 1 ≤ 2 * (s ^ 8) ^ g := by
    have := hB.trans (Nat.pow_le_pow_left c1 g)
    have : 1 ≤ (s ^ 8) ^ g := Nat.one_le_pow _ _ (by positivity)
    omega
  calc _ ≤ 8 * s ^ 8 * s ^ 15 * s ^ 10 * s ^ 25 * (2 * (s ^ 8) ^ g) := by unfold combined_degree_parameter; gcongr
    _ = 16 * s ^ (58 + 8 * g) := by ring
    _ ≤ s * s ^ (58 + 8 * g) := Nat.mul_le_mul_right _ pow_k_eq_16
    _ = s ^ (59 + 8 * g) := by ring
    _ ≤ (δ ^ 14) ^ (59 + 8 * g) := Nat.pow_le_pow_left (by omega) _
    _ = _ := (pow_mul _ _ _).symm

theorem power_inequality_with_log {x H T D t h C : ℝ} {e e' : ℕ} (hx : 2 ≤ x) (hH : 0 ≤ H) (hT : 1 ≤ T) (hC₀ : 0 ≤ C) (hC : C ≤ x ^ e)
    (he : e + 434 ≤ e') (hD : D ≤ (x + 2) ^ 210 * (H + T)) (ht : t ≤ C * (D + T))
    (hh : h ≤ (x + 2) ^ 6 * (H + 1 + t)) : h ≤ x ^ e' * (H + T) := by
  have h1 : 1 ≤ x := by linarith
  have h2 : x + 2 ≤ x ^ 2 := by nlinarith
  have a1 := pow_le_pow_left₀ (by linarith) h2 210
  have a2 := pow_le_pow_left₀ (by linarith) h2 6
  have a3 : 1 ≤ (x ^ 2) ^ 210 := one_le_pow₀ (one_le_pow₀ h1)
  have a_le_t_minus_invR_times_J_with_Q : 1 ≤ x ^ e := one_le_pow₀ h1
  have ackermann_bound_by_A : x ^ (e + 434) = x ^ 2 * ((x ^ 2) ^ 6 * (x ^ e * (x ^ 2) ^ 210)) := by ring
  have iterate_ack_four_le_ack_six : 0 ≤ (x + 2) ^ 6 := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 he) (by linarith))
  rw [ackermann_bound_by_A]
  generalize (x ^ 2) ^ 210 = c at *
  generalize (x + 2) ^ 210 = c' at *
  generalize (x ^ 2) ^ 6 = a at *
  generalize (x + 2) ^ 6 = a' at *
  generalize x ^ e = y at *
  have index_three : H + T ≤ c * (H + T) := le_mul_of_one_le_left (by linarith) a3
  have exponential_size_bound : D + T ≤ 2 * (c * (H + T)) := by linarith [mul_le_mul_of_nonneg_right a1 (show 0 ≤ H + T by linarith)]
  have product_le_exponential : t ≤ y * (2 * (c * (H + T))) :=
    ht.trans ((mul_le_mul_of_nonneg_left exponential_size_bound hC₀).trans (mul_le_mul_of_nonneg_right hC (by linarith)))
  have card_le_two_pow_threshold : c * (H + T) ≤ y * (c * (H + T)) := le_mul_of_one_le_left (by linarith) a_le_t_minus_invR_times_J_with_Q
  have complex_expression_le_bound : h ≤ a * (3 * (y * (c * (H + T)))) :=
    hh.trans ((mul_le_mul_of_nonneg_left (by linarith) iterate_ack_four_le_ack_six).trans (mul_le_mul_of_nonneg_right a2 (by linarith)))
  have bound_le_two_pow_threshold := mul_le_mul_of_nonneg_right (show 3 ≤ x ^ 2 by linarith)
    (show 0 ≤ a * (y * (c * (H + T))) from mul_nonneg (by linarith) (by linarith))
  linarith

theorem lift_linear_bound {g g' : ℕ} (h : 14 + g = g') : 14 * (59 + 8 * 2 ^ g) + 434 ≤ 2 ^ g' := by
  have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  rw [← h, pow_add]
  omega

theorem main_conclusion_number_field_height_descent (hC : reduction_mod_p_existence_bezout_approximation_main) : root_height_bound_statement := by
  intro δ K _ _ i G H total_coeff_degree h_pow_bound_8 hH P hP j
  obtain ⟨N, hN, G', α, β, lam, h_condition_3, h_is_unit_diff, h_cone_admissibility⟩ := schanuel_implies_auxiliary_height schanuel_height_bound_main_result finite_place_uniformizer_existence
    (five_hypotheses_to_rational_and_integrality valuation_finiteness_result derivation_ratio_height_bound_holds (main_theorem_height_bound_transcendence derivation_ratio_height_bound_holds) finite_place_uniformizer_existence cramer_vector) main_result_10
    mk_n_pair auxiliary_relation_transfer_height_bound_transcendence_3 δ K i G H total_coeff_degree h_pow_bound_8 hH
  obtain ⟨B, hB, h_nondeg_jacobian_lift⟩ := hC _ (D.lower_bound_five_root_height_bounds_3_2 (28 * δ ^ 9) N)
  have hδ : 2 ≤ δ := h_condition_3.N2.trans hN
  have hx : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
  have h_alg_indep_apply : 0 ≤ H := (D.approximation_condition_weighted_triple_approximation.height_nonneg_height_and_house_sum_bounds _).trans (hH 0)
  have hT := field_lower_bound.trans (height_bound_constant_leq_complexity K)
  have hfe : ((δ : ℝ) + 2) ^ 210 * (H + height_bound_constant_def K) ≤ ((δ : ℝ) + 2) ^ 210 * (H + number_field_height_complexity K) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (height_bound_constant_leq_complexity K))
      (pow_nonneg (add_nonneg (Nat.cast_nonneg δ) zero_le_two) _)
  have hb := (Nat.cast_le (α := ℝ)).2 (growth_bound_square hδ hN hB)
  have he : 14 * (59 + 8 * 2 ^ 406) + 434 ≤ 2 ^ 420 := lift_linear_bound rfl
  clear hB
  generalize 14 * (59 + 8 * 2 ^ 406) = e at hb he
  generalize 2 ^ 420 = e' at he ⊢
  rw [Nat.cast_pow] at hb
  rcases h_cone_admissibility P hP j with h | ⟨s, t, hst, h⟩
  · exact power_inequality_with_log (C := 1) (t := diophantine_approximation_height_bounds.ht (P j)) hx h_alg_indep_apply hT zero_le_one (one_le_pow₀ (by linarith)) he (h.trans hfe)
      (by linarith) (le_trans (by linarith) (le_mul_of_one_le_left
        (by linarith [D.approximation_condition_weighted_triple_approximation.height_nonneg_height_and_house_sum_bounds (P j)]) (one_le_pow₀ (by linarith))))
  · exact power_inequality_with_log hx h_alg_indep_apply hT (Nat.cast_nonneg _) hb he (h_is_unit_diff.trans hfe)
      (distance_sum_lower_bound degree_bound_satisfies_descent_step satisfies_algebraic_number_theory_minkowski_3 auxiliary_polynomial_condition_combined_holds opaque_main_result_applies D.instance_irreducibility_height_bounds_3 (h_nondeg_jacobian_lift K) h_condition_3 hst) h

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
