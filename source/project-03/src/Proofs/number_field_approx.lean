module
public import Proofs.iterated_growth_bounds
public import Proofs.minkowski_integral_approx
import all Proofs.minkowski_integral_approx

@[expose] public section

noncomputable section

open NumberField Module InfinitePlace
open bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem approximate_integer_in_number_field (F : Type) [Field F] [NumberField F] (c : F) :
    ∃ z : 𝓞 F, ∀ v : InfinitePlace F, v (c - z) ≤
      Real.exp (((finrank ℚ F * 2 ^ ((finrank ℚ F + 2) * finrank ℚ F) + finrank ℚ F + 1 : ℕ) : ℝ) *
        (1 + Real.log |(discr F : ℝ)|)) := by
  set d := finrank ℚ F with hd
  set A : ℝ := d * 2 ^ ((d + 2) * d)
  have hcast : ((d * 2 ^ ((d + 2) * d) + d + 1 : ℕ) : ℝ) = A + d + 1 := by push_cast [A]; ring
  rw [hcast]
  obtain ⟨θ, hθ, sum_in_module⟩ := exists_integral_primitive_with_bounded_places F
  set N : ℝ := ((discr F).natAbs : ℝ)
  have hN : N = |(discr F : ℝ)| := by simp [N, Nat.cast_natAbs]
  have hN1 : 1 ≤ N := by
    simp only [N, Nat.one_le_cast]
    exact Int.natAbs_pos.mpr (discr_ne_zero F)
  set M : ℝ := Real.sqrt N * 2 ^ finrank ℚ F + 2
  have hM1 : 1 ≤ M := le_add_of_nonneg_of_le (by positivity) (by norm_num)
  have hMN : M ≤ 2 ^ (d + 2) * N := by
    have hs : Real.sqrt N ≤ N := Real.sqrt_le_left (by linarith) |>.mpr (by nlinarith)
    have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    simp only [M, ← hd, pow_add]
    nlinarith
  obtain ⟨z, hz⟩ := extend_metric_to_depth_n F θ hθ M hM1 sum_in_module c
  refine ⟨z, fun v => (hz v).trans ?_⟩
  rw [← hd, ← hN, mul_add, mul_one, Real.exp_add, mul_comm (A + d + 1) (Real.log N),
    ← Real.rpow_def_of_pos (by linarith)]
  have hA : 0 ≤ A := by positivity
  calc (d : ℝ) * M ^ d ≤ d * (2 ^ (d + 2) * N) ^ d := by gcongr
    _ = A * N ^ d := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ Real.exp (A + d + 1) * N ^ (A + d + 1) := by
        gcongr
        · linarith [Real.add_one_le_exp (A + d + 1), (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        · rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

theorem approximation_bound_in_number_field {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {F : Type} [Field F] [NumberField F]
    (hd : finrank ℚ F ≤ G^[i] b) (c : F) :
    ∃ z : 𝓞 F, ∀ v : InfinitePlace F,
      v (c - z) ≤ Real.exp ((G^[i + 8] b : ℕ) * (1 + Real.log |(discr F : ℝ)|)) := by
  set n := finrank ℚ F
  have h2 : n + 2 ≤ G^[i + 1 + 1] b := hG.iterate_succ_strict_growth (hG.iterate_succ_strict_growth hd)
  have h3 : (n + 2) * n ≤ G^[i + 1 + 1 + 1] b := hG.dual_scalar_mul_le h2 (hG.up hd (by omega))
  have h4 : 2 ^ ((n + 2) * n) ≤ G^[i + 1 + 1 + 1 + 1] b := hG.two_pow_le_next_iterate h3
  have h5 : n * 2 ^ ((n + 2) * n) ≤ G^[i + 1 + 1 + 1 + 1 + 1] b := hG.dual_scalar_mul_le (hG.up hd (by omega)) h4
  have reduction_coordinate_height_dichotomy : n * 2 ^ ((n + 2) * n) + n ≤ G^[i + 1 + 1 + 1 + 1 + 1 + 1] b :=
    hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h5 (hG.up hd (by omega))
  have h7 : n * 2 ^ ((n + 2) * n) + n + 1 ≤ G^[i + 8] b := hG.up (hG.iterate_succ_strict_growth reduction_coordinate_height_dichotomy) (by omega)
  have nonvanishing_log_representation : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  obtain ⟨z, hz⟩ := approximate_integer_in_number_field F c
  refine ⟨z, fun v => (hz v).trans (Real.exp_le_exp.mpr ?_)⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h7) nonvanishing_log_representation

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
