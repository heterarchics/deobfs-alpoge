module

public import Proofs.norm_radius_bounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

theorem height_bound_from_rank_field_valuation_galois {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (hM : M.top_val = 1) {z : M.F} {R : ℕ}
    (h : is_step_function_matrix_step_filtration_foundations z R) : norm_from_origin z ≤ R := by
  have hsq := h.sq_norm_eq_integral_sq
  set g : ℝ → ℝ := fun a => finite_strict_complete_distance.is_pow_of_succ (z.step a) with hg
  have hanti : ∀ a b : ℝ, a ≤ b → g b ≤ g a := fun a b hab =>
    finite_strict_complete_distance.val_strictMono_x.monotone (z.anti hab)
  have hS : ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * finite_strict_complete_distance.is_pow_of_succ (z.step (R - i)) ≤ 0 := by
    have hrefl := Finset.sum_range_reflect
      (fun i : ℕ => (2 * (R - i : ℝ) - 1) * finite_strict_complete_distance.is_pow_of_succ (z.step (R - i))) (2 * R)
    have h2 : 2 * ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * finite_strict_complete_distance.is_pow_of_succ (z.step (R - i)) =
        ∑ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * finite_strict_complete_distance.is_pow_of_succ (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * finite_strict_complete_distance.is_pow_of_succ (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) := by
      rw [Finset.sum_add_distrib, hrefl]; ring
    have log_height_bound : ∀ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * finite_strict_complete_distance.is_pow_of_succ (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * finite_strict_complete_distance.is_pow_of_succ (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) ≤ 0 := by
      intro i hi
      have hi' : i < 2 * R := Finset.mem_range.1 hi
      have hc : (((2 * R - 1 - i : ℕ)) : ℝ) = 2 * R - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have key : ∀ a b : ℝ, (a - b) * (g a - g b) ≤ 0 := by
        intro a b
        rcases le_total a b with hab | hab
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hanti a b hab])
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hanti b a hab])
      have := key (R - i) (R - (2 * R - 1 - i))
      simp only [hg] at this
      nlinarith [this]
    linarith [Finset.sum_nonpos log_height_bound]
  rw [hM, mul_one] at hsq
  have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith [norm_nonneg_normed_cone_structure_3 z, sq_nonneg (norm_from_origin z - R), sq_nonneg (norm_from_origin z + R)]

theorem height_bound_from_rank_dual {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} (hM : M.top_val = 1) {z : M.F} {R : ℕ}
    (h : is_step_function_matrix_step_filtration_foundations z R) : norm_from_origin z.is_rat_of ≤ R :=
  (step_function_structure_entropy_decomposition_determinant.le_R (by rw [finite_strict_complete_distance.val_eq_M_val]; exact hM) z).trans (height_bound_from_rank_field_valuation_galois hM h)

end additive_combinatorics_sieve.Field
