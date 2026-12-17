import Proofs.descent_approximation_framework
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework
open Metric
theorem three_way_shifted_sum : complex_function_norm_bound_descent_approximation_framework := by
  intro n
  induction n with
  | zero => intro f r η M _ height_zero_real _ hM hη q hq
            have := hM q (by rw [mem_ball_zero_iff]; linarith)
            have := (norm_nonneg _).trans (hη 0 (mem_ball_self height_zero_real))
            simp only [pow_zero, div_one]; linarith
  | succ n ih =>
    intro f r η M hf height_zero_real r1 hM hη q hq
    have k : ∀ R C : ℝ, 0 < R → R ≤ 1 → (∀ s ∈ ball (0 : ℂ) R, ‖f s‖ ≤ C) → ∀ s ∈ ball (0 : ℂ) R, ‖dslope f 0 s‖ ≤ 2 * C / R :=
      fun R C pair_relation_def bad_reduction_condition h s hs => Complex.norm_dslope_le_div_of_mapsTo_ball (hf.mono (ball_subset_ball bad_reduction_condition)) (fun x hx => by
        rw [mem_closedBall, dist_eq_norm]
        linarith [norm_sub_le (f x) (f 0), h x hx, h 0 (mem_ball_self pair_relation_def)]) hs
    have a := ih (dslope f 0) r _ _ ((Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hf) height_zero_real r1
      (k 1 M one_pos le_rfl hM) (k r η height_zero_real r1 hη) q hq
    have b := hη 0 (mem_ball_self height_zero_real)
    have e0 := (norm_nonneg _).trans b
    have c : f q = f 0 + q • dslope f 0 q := by
      have := sub_smul_dslope f 0 q
      rw [sub_zero] at this
      rw [this]; abel
    have d : η ≤ η / r ^ (n + 1) := le_div_self e0 (pow_pos height_zero_real _) (pow_le_one₀ height_zero_real.le r1)
    have e : ‖f q‖ ≤ η + 1 / 4 * ‖dslope f 0 q‖ := by
      rw [c]
      refine (norm_add_le _ _).trans (add_le_add b ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
    have g1 : 2 * (2 * η / r) / r ^ n = 4 * (η / r ^ (n + 1)) := by field_simp; ring
    have g2 : 2 * M / 1 / 2 ^ n = 4 * (M / 2 ^ (n + 1)) := by field_simp; ring
    rw [g1, g2] at a
    rw [mul_div_assoc]
    linarith
end almost_complex_lattice_automorphic.descent_approximation_framework
