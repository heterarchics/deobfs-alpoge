module
public import Proofs.evaluation_subspace_matrix

@[expose] public section

noncomputable section
open scoped BigOperators NNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.measure_step_function

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem measure_top_unit_eq_one : finite_strict_complete_distance.is_pow_of_succ (⊤ : h.W.M.Sub Unit) = 1 := by
  rw [finite_strict_complete_distance.rank_top_formula, h.W.mass]; simp

theorem step_function_inclusion_exclusion (x : h.W.M.F) (b i : ℕ) (hi : i < 2 * (2 * b)) :
    finite_strict_complete_distance.is_pow_of_succ ((x.is_rat_trunc ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - (i : ℝ))) +
        finite_strict_complete_distance.is_pow_of_succ ((x.is_rat_trunc (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - (i : ℝ))) -
        2 * finite_strict_complete_distance.is_pow_of_succ ((x.is_rat_trunc ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - (i : ℝ)) ⊓
          (x.is_rat_trunc (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - (i : ℝ))) =
      if i < b then finite_strict_complete_distance.is_pow_of_succ (x.step (((2 * b : ℕ) : ℝ) - (i : ℝ)))
      else if i < 3 * b then 0 else 1 - finite_strict_complete_distance.is_pow_of_succ (x.step (((2 * b : ℕ) : ℝ) - (i : ℝ))) := by
  have corollary_Q : ((2 * b : ℕ) : ℝ) = 2 * (b : ℝ) := by push_cast; ring
  have hi' : (i : ℝ) < 4 * b := by
    have : ((i : ℕ) : ℝ) < ((2 * (2 * b) : ℕ) : ℝ) := by exact_mod_cast hi
    push_cast at this; linarith
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have c1 : ¬ (((2 * b : ℕ) : ℝ) - (i : ℝ) ≤ -((2 * b : ℕ) : ℝ)) := by rw [corollary_Q]; linarith
  have c2 : ((2 * b : ℕ) : ℝ) - (i : ℝ) ≤ ((2 * b : ℕ) : ℝ) := by linarith
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, NNReal.coe_natCast, if_neg c1, if_pos c2]
  rcases lt_or_ge i b with h1 | h1
  · have hr : (b : ℝ) < ((2 * b : ℕ) : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < b := by exact_mod_cast h1
      rw [corollary_Q]; linarith
    have d1 : ¬ (((2 * b : ℕ) : ℝ) - (i : ℝ) ≤ -(b : ℝ)) := by linarith
    rw [if_neg d1, if_neg (not_le.2 hr), if_pos h1, inf_bot_eq, finite_strict_complete_distance.rank_bot_zero]; ring
  rcases lt_or_ge i (3 * b) with h2 | h2
  · have hr1 : -(b : ℝ) < ((2 * b : ℕ) : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < 3 * b := by exact_mod_cast h2
      rw [corollary_Q]; linarith
    have norm_inv_two_real_le_one : ((2 * b : ℕ) : ℝ) - (i : ℝ) ≤ b := by
      have : (b : ℝ) ≤ i := by exact_mod_cast h1
      rw [corollary_Q]; linarith
    rw [if_neg (not_le.2 hr1), if_pos norm_inv_two_real_le_one, if_neg (not_lt.2 h1), if_pos h2, inf_idem]; ring
  · have hr : ((2 * b : ℕ) : ℝ) - (i : ℝ) ≤ -(b : ℝ) := by
      have : (3 * b : ℝ) ≤ i := by exact_mod_cast h2
      rw [corollary_Q]; linarith
    rw [if_pos hr, if_neg (not_lt.2 h1), if_neg (not_lt.2 h2), inf_top_eq, measure_top_unit_eq_one]; ring

theorem sum_step_function_reindex (x : h.W.M.F) (b : ℕ) :
    ∑ i : Fin (2 * (2 * b)),
        ((finite_strict_complete_distance.is_pow_of_succ ((x.is_rat_trunc ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((i : ℕ) : ℝ))) -
            finite_strict_complete_distance.is_pow_of_succ ((x.is_rat_trunc ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ⊓
              (x.is_rat_trunc (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((i : ℕ) : ℝ)))) +
          (finite_strict_complete_distance.is_pow_of_succ ((x.is_rat_trunc (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((i : ℕ) : ℝ))) -
            finite_strict_complete_distance.is_pow_of_succ ((x.is_rat_trunc ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ⊓
              (x.is_rat_trunc (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((i : ℕ) : ℝ))))) =
      ∑ a ∈ Finset.Ioc b (2 * b), (finite_strict_complete_distance.is_pow_of_succ (x.step (a : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ (x.step (1 - (a : ℝ)))) := by
  set g : ℕ → ℝ := fun i => if i < b then finite_strict_complete_distance.is_pow_of_succ (x.step (((2 * b : ℕ) : ℝ) - (i : ℝ)))
      else if i < 3 * b then 0 else 1 - finite_strict_complete_distance.is_pow_of_succ (x.step (((2 * b : ℕ) : ℝ) - (i : ℝ))) with hg
  trans ∑ i : Fin (2 * (2 * b)), g i
  · exact Finset.sum_congr rfl fun i _ => by
      have := step_function_inclusion_exclusion h x b i i.2
      simp only [hg]; linarith
  rw [Fin.sum_univ_eq_sum_range g, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive g (Nat.zero_le b) (show b ≤ 2 * (2 * b) by omega),
    ← Finset.sum_Ico_consecutive g (show b ≤ 3 * b by omega) (show 3 * b ≤ 2 * (2 * b) by omega)]
  have hmid : ∑ i ∈ Finset.Ico b (3 * b), g i = 0 := Finset.sum_eq_zero fun i hi => by
    rw [Finset.mem_Ico] at hi
    simp only [hg, if_neg (not_lt.2 hi.1), if_pos hi.2]
  have hlo : ∑ i ∈ Finset.Ico 0 b, g i =
      ∑ j ∈ Finset.range b, finite_strict_complete_distance.is_pow_of_succ (x.step ((b + 1 + j : ℕ) : ℝ)) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.sub_zero, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    show g (0 + (b - 1 - j)) = _
    rw [zero_add]
    simp only [hg, if_pos (show b - 1 - j < b by omega)]
    rw [show ((2 * b : ℕ) : ℝ) - ((b - 1 - j : ℕ) : ℝ) = ((b + 1 + j : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : j ≤ b - 1), Nat.cast_sub (by omega : 1 ≤ b)]; push_cast; ring]
  have hhi : ∑ i ∈ Finset.Ico (3 * b) (2 * (2 * b)), g i =
      ∑ j ∈ Finset.range b, (1 - finite_strict_complete_distance.is_pow_of_succ (x.step (1 - ((b + 1 + j : ℕ) : ℝ)))) := by
    rw [Finset.sum_Ico_eq_sum_range, show 2 * (2 * b) - 3 * b = b by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg, if_neg (show ¬ (3 * b + j < b) by omega), if_neg (show ¬ (3 * b + j < 3 * b) by omega)]
    rw [show ((2 * b : ℕ) : ℝ) - ((3 * b + j : ℕ) : ℝ) = 1 - ((b + 1 + j : ℕ) : ℝ) by push_cast; ring]
  have hR : ∑ a ∈ Finset.Ioc b (2 * b), (finite_strict_complete_distance.is_pow_of_succ (x.step (a : ℝ)) + 1 - finite_strict_complete_distance.is_pow_of_succ (x.step (1 - (a : ℝ)))) =
      ∑ j ∈ Finset.range b, (finite_strict_complete_distance.is_pow_of_succ (x.step ((b + 1 + j : ℕ) : ℝ)) + 1 -
        finite_strict_complete_distance.is_pow_of_succ (x.step (1 - ((b + 1 + j : ℕ) : ℝ)))) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range, show 2 * b + 1 - (b + 1) = b by omega]
  rw [hmid, hlo, hhi, hR, zero_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.measure_step_function
