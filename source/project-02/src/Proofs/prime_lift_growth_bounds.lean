import Proofs.derivation_height_bundle
import Proofs.valuation_conductor_properties

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle
namespace minpoly_height_bound_property

open MvPolynomial Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.matrix_reduction_step

theorem sub_unit_bound_at_most_one (N : ℕ) : height_bound_framework_2.top_val ((Finset.range (N + 1)).subtype Nat.Prime) ≤ (N + 1) * N := by
  unfold height_bound_framework_2.top_val
  calc ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, Real.log ((q : ℕ) : ℝ)
      ≤ ∑ q ∈ (Finset.range (N + 1)).subtype Nat.Prime, (N : ℝ) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have h_rat_between : (q : ℕ) ≤ N := by
          have h := Finset.mem_subtype.1 hq
          rw [Finset.mem_range] at h
          omega
        have zero_character_bounded_denominator : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
        have h_common_denom_2 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h_rat_between
        linarith [Real.log_le_sub_one_of_pos zero_character_bounded_denominator]
    _ = ((Finset.range (N + 1)).subtype Nat.Prime).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N + 1) * N := by
        have h : ((Finset.range (N + 1)).subtype Nat.Prime).card ≤ N + 1 := by
          rw [Finset.card_subtype]
          exact (Finset.card_filter_le _ _).trans (by simp)
        have h' : (((Finset.range (N + 1)).subtype Nat.Prime).card : ℝ) ≤ N + 1 := by exact_mod_cast h
        exact mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg N)

theorem fraction_inequality_bound_matrix_valuation_growth_bounds {J A : ℝ} {g g₂ : ℕ} (hg : g + 1 ≤ g₂) (h_poly_coeff_nonneg : 0 ≤ A)
    (hA : ((g + 1) * (g + 2) : ℝ) * A ≤ J) : A + J / (g₂ + 1) ≤ J / (g + 1) := by
  have left_kernel_of_one_minus_eps : 0 ≤ J := le_trans (by positivity) hA
  have hg' : ((g + 1 : ℕ) : ℝ) ≤ g₂ := by exact_mod_cast hg
  push_cast at hg'
  have h1 : J / (g₂ + 1) ≤ J / (g + 2) := div_le_div_of_nonneg_left left_kernel_of_one_minus_eps (by positivity) (by linarith)
  have h2 : A ≤ J / ((g + 1) * (g + 2)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_comm (((g : ℝ) + 1) * (g + 2)) A]
  have h3 : J / (g + 1) = J / (g + 2) + J / ((g + 1) * (g + 2)) := by
    field_simp
    ring
  linarith

theorem lift_growth_bound_matrix_valuation_growth_bounds {G G' : ℕ → ℕ} (hL : Lift G G') {g g' N c : ℕ} (hg : g ≤ g') (hN : N ≤ G^[3] g)
    (hc : c ≤ G^[3] g) : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G' g' := by
  have hG := hL.1
  have h0 : g + 3 ≤ G^[3] g := hG.iterate_growth_bound_growing_function_iteration_bounds 3 g
  have h1 : N + 1 ≤ G^[4] g := hG.c_plus_8_le_C hN (by omega)
  have h2 : (N + 1) * N ≤ G^[5] g := hG.entropy_subadditive h1 (hG.up hN (by norm_num))
  have h3 : 2 * N ≤ G^[4] g := by rw [two_mul]; exact hG.c_plus_8_le_C hN hN
  have h4 : (N + 1) * N + 2 * N ≤ G^[6] g := hG.c_plus_8_le_C h2 (hG.up h3 (by norm_num))
  have h5 : (N + 1) * N + 2 * N + c ≤ G^[7] g := hG.c_plus_8_le_C h4 (hG.up hc (by norm_num))
  have reduction_coordinate_height_dichotomy : (g + 1) * (g + 2) ≤ G^[4] g := hG.entropy_subadditive (by omega) (by omega)
  have h7 : (g + 1) * (g + 2) * ((N + 1) * N + 2 * N + c) ≤ G^[8] g := hG.entropy_subadditive (hG.up reduction_coordinate_height_dichotomy (by norm_num)) h5
  exact hL.le (h7.trans (hG.lift_iterate_monotone le_rfl hg)) (by norm_num)

end minpoly_height_bound_property
end bounded_height_framework.height_conjecture_bundle
