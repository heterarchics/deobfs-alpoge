module

public import Proofs.power_values_separable_poly
import Proofs.valuation_root_finiteness
import Proofs.valuation_separation_bound
import Proofs.poslog_height_upper_bound
import Proofs.integer_height_log_bound
import Proofs.falling_factorial_separable
import Proofs.valuation_height_triangle
import Proofs.natural_number_height_bound

@[expose] public section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

private theorem aeval_nonzero_condition {F : Type} [Field F] [NumberField F] {p : ℤ[X]}
    {x : F} {J : ℕ} (hx : aeval x p = 0) (hp : ∀ i : ℕ, i < J → p.eval (i : ℤ) ≠ 0) :
    aeval x (falling_factorial_polynomial J) ≠ 0 := by
  simp only [falling_factorial_polynomial, map_prod, map_sub, aeval_X, map_natCast]
  refine Finset.prod_ne_zero_iff.mpr fun i hi h => hp i (Finset.mem_range.mp hi) ?_
  rw [sub_eq_zero] at h
  rw [h, aeval_def, eval₂_at_natCast, eq_intCast, Int.cast_eq_zero] at hx
  exact_mod_cast hx

private theorem sum_log_weighted_monotone {g J : ℕ} (left_kernel_of_one_minus_eps : J ≤ g) :
    ∑ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) * (g + 1) := by
  have hJ' : (J : ℝ) ≤ g := by exact_mod_cast left_kernel_of_one_minus_eps
  have log_height_bound : ∀ i ∈ Finset.range J, (Real.log (i + 1) + Real.log 2) / 2 ≤ (g : ℝ) + 1 := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ g := by exact_mod_cast (Finset.mem_range.mp hi).trans_le left_kernel_of_one_minus_eps
    have h₁ := Real.log_le_sub_one_of_pos (x := (i : ℝ) + 1) (by positivity)
    have h₂ := Real.log_le_sub_one_of_pos (x := (2 : ℝ)) two_pos
    linarith
  refine (Finset.sum_le_sum log_height_bound).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  gcongr

private theorem lift_plus_quadratic_bound {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G g + g * (g + 1) ≤ G' g := by
  have h₀ : g ≤ G^[0] g := le_rfl
  have h₁ : G g ≤ G^[1] g := hG.1.iterate_bound_apply_g h₀
  have h₂ : g * G g ≤ G^[2] g := hG.1.entropy_subadditive (hG.1.up h₀ (Nat.zero_le 1)) h₁
  have h₃ : G g + g * G g ≤ G^[3] g := hG.1.c_plus_8_le_C (hG.1.up h₁ (by norm_num)) h₂
  have h₄ : g * (g + 1) ≤ g * G g := Nat.mul_le_mul_left _ (hG.1.lower_tail_sup g)
  exact hG.le (i := 3) (by omega) (by norm_num)

theorem lift_implies_height_bound_condition : implication_chain_2_algebraic_height_bounds_2 := by
  intro G G' hG h_theta_diff_2 g J F _ _ hd left_kernel_of_one_minus_eps p x D hD hdvd hx hp
  have has_deriv_at_smul_single := h_theta_diff_2 g (finrank ℚ F) J hd left_kernel_of_one_minus_eps F rfl x
    (aeval_nonzero_condition hx fun i hi => (hp i hi).1)
  rw [(main_result_4 J).2] at has_deriv_at_smul_single
  have h_factorization_7 := diophantine_square_bounded_propositions.main_inequality_implication_result height_module_instance_valuation_height_bounds_5
    integer_height_log_bound_holds diophantine_square_bounded_propositions.valuation_separation_bound_diophantine_square_bounded_propositions_2 F p x J D hD hdvd hx hp
  have hsum : ∑ i ∈ Finset.range J, ht (x - (i : F)) / 2 ≤
      ∑ i ∈ Finset.range J, (ht x / 2 + (Real.log (i + 1) + Real.log 2) / 2) :=
    Finset.sum_le_sum fun i _ => by
      linarith [height_triangle_inequality_valuation_height_bounds_5_3 F x i, natural_number_height_bound_2 F i]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hC : ((G g : ℕ) : ℝ) + g * (g + 1) ≤ G' g := by exact_mod_cast lift_plus_quadratic_bound hG g
  have nonvanishing_log_representation := sum_log_weighted_monotone (g := g) left_kernel_of_one_minus_eps
  linarith

end valuation_height_bounds_4.algebraic_height_bounds
