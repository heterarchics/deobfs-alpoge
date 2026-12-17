module
public import Proofs.cubic_moment_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds

open bounded_height_framework.V.algebraic_independence_bounding

namespace lift_growth_iteration

private theorem frame_growth_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)

private theorem monotone_fn_geq_id {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : id ≤ G := fun b => by
  have := frame_growth_lower_bound hG b
  simp only [id]
  omega

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (monotone_fn_geq_id hG) hij b

private theorem iterate_two_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) : G (2 * n + 2) ≤ G^[2] n := by
  have h : 2 * n + 2 ≤ G n := by
    refine le_trans ?_ (hG.2 n)
    calc 2 * n + 2 ≤ (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  simpa [Function.iterate_succ_apply'] using hG.1 h

private theorem iterate_four_lower_bound_lift_growth_iteration {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (n : ℕ) :
    (44 * (n + 1)) ^ 7 ≤ G^[4] n := by
  set d := G^[2] n with hd
  have moller_column_decomposition : n + 2 ≤ d := by
    have h1 := frame_growth_lower_bound hG n
    have h2 : G^[1] n ≤ G^[2] n := iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) n
    simp only [Function.iterate_one] at h2
    omega
  have modular_difference_expression_derivative : 256 ≤ d := by
    have h1 : 2 ≤ G n := le_trans (by omega) (frame_growth_lower_bound hG n)
    have h2 : G 2 ≤ G (G n) := hG.1 h1
    have h3 : (2 + 2) ^ (2 + 2) ≤ G 2 := hG.2 2
    simp only [hd, Function.iterate_succ_apply', Function.iterate_zero_apply] at *
    norm_num at h3
    omega
  have field_descent_to_valuation : (d + 2) ^ (d + 2) ≤ G^[3] n := by
    rw [Function.iterate_succ_apply']
    exact hG.2 d
  have im_lower_bound_relaxation : G^[3] n ≤ G^[4] n := iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) n
  set e := d + 2 with he
  have h_n_bound_2 : 44 * (n + 1) ≤ e ^ 2 := by nlinarith
  calc (44 * (n + 1)) ^ 7 ≤ (e ^ 2) ^ 7 := Nat.pow_le_pow_left h_n_bound_2 7
    _ = e ^ 14 := by rw [← pow_mul]
    _ ≤ e ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[4] n := le_trans field_descent_to_valuation im_lower_bound_relaxation

private theorem log_inequality_bound_lift_growth_iteration (n : ℕ) : 28 * (n + 1) / Real.log 2 + 3 ≤ 44 * ((n : ℝ) + 1) := by
  have hl := Real.log_two_gt_d9
  have h_last_bound : (0 : ℝ) < Real.log 2 := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 28 * ((n : ℝ) + 1) / Real.log 2 ≤ 41 * ((n : ℝ) + 1) := by
    rw [div_le_iff₀ h_last_bound]
    nlinarith
  linarith

private theorem lift_growth_bound_lift_growth_iteration {G G' : ℕ → ℕ} (h : Lift G G') (n : ℕ) :
    (44 * (n + 1)) ^ 7 * G (2 * n + 2) ≤ G' n := by
  have hG := h.1
  set W := G^[4] n with hW
  have hM : G (2 * n + 2) ≤ W := le_trans (iterate_two_bound hG n) (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) n)
  have hK : (44 * (n + 1)) ^ 7 ≤ W := iterate_four_lower_bound_lift_growth_iteration hG n
  have h5 : G W = G^[5] n := (Function.iterate_succ_apply' G 4 n).symm
  calc (44 * (n + 1)) ^ 7 * G (2 * n + 2) ≤ W * W := Nat.mul_le_mul hK hM
    _ ≤ (W + 2) ^ 2 := by nlinarith
    _ ≤ (W + 2) ^ (W + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G W := hG.2 W
    _ = G^[5] n := h5
    _ ≤ G^[99] n := iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) n
    _ ≤ G' n := h.2 n

end lift_growth_iteration

theorem lift_growth_bound_holds : lift_growth_iteration := by
  intro G G' h n
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ 28 * (n + 1) / Real.log 2 + 3 := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hA := pow_le_pow_left₀ h_poly_coeff_nonneg (lift_growth_iteration.log_inequality_bound_lift_growth_iteration n) 7
  have hN : (((44 * (n + 1)) ^ 7 * G (2 * n + 2) : ℕ) : ℝ) ≤ (G' n : ℝ) := by
    exact_mod_cast lift_growth_iteration.lift_growth_bound_lift_growth_iteration h n
  push_cast at hN
  calc (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ)
      ≤ (44 * ((n : ℝ) + 1)) ^ 7 * (G (2 * n + 2) : ℝ) :=
        mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
    _ ≤ G' n := hN

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
