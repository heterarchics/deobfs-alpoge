module

public import Proofs.indicator_offset_bounds

@[expose] public section

open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.indicator_weight_kernel_identities

variable {n : ℕ} (o : Fin n)

theorem indicator_sum_single (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (character_existence_on_fiber o t j : ℝ) * f j = t * f o := by
  rw [Finset.sum_eq_single o (fun j _ hj => by simp [character_existence_on_fiber, hj]) (by simp)]
  simp [character_existence_on_fiber]

theorem indicator_coefficient_formula (t : ℝ≥0) (l : ℕ) : tag_of (character_existence_on_fiber o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [tag_of, Finset.sum_eq_single o (fun j _ hj => by simp [character_existence_on_fiber, hj]) (by simp)]
  simp [character_existence_on_fiber]

theorem cumulative_sum_recurrence (i : ℕ) : indicator_offset o (i + 1) = indicator_offset o i + character_existence_on_fiber o 1 := by
  funext j
  simp only [indicator_offset, character_existence_on_fiber, Pi.add_apply]
  split_ifs <;> simp

theorem indicator_out_of_range_zero (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : tag_of (indicator_offset o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [indicator_offset, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | rfl | omega

theorem indicator_difference_identity_indicator_weight_kernel_identities (i : ℕ) (j : Fin n) :
    (indicator_offset o i j : ℝ) - character_existence_on_fiber o i j = if (j : ℕ) < o then 1 else 0 := by
  by_cases hj : j = o
  · subst hj; simp [indicator_offset, character_existence_on_fiber]
  · simp only [indicator_offset, character_existence_on_fiber, hj, ite_false, Fin.lt_def]
    split_ifs <;> simp

private theorem nonarchimedean_sum_bound_field_jacobian_criterion_main_2 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (o : ℕ) then f j else 0) n, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have := o.isLt
  omega

theorem double_sum_bounded_by_o_sq_n_div_two (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((indicator_offset o i j : ℝ) - character_existence_on_fiber o i j) * (indicator_offset o i j' - character_existence_on_fiber o i j') * (min (j : ℕ) j' + 1)
      ≤ (o : ℕ) ^ 2 * n / 2 := by
  have hT : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.isLt
  calc _ ≤ ∑ j : Fin n, ∑ j' : Fin n,
        (if (j : ℕ) < o then 1 else 0) * (if (j' : ℕ) < o then (j' : ℝ) + 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
        rw [indicator_difference_identity_indicator_weight_kernel_identities, indicator_difference_identity_indicator_weight_kernel_identities]
        split_ifs <;> norm_num
    _ ≤ (o : ℕ) ^ 2 * n / 2 := by
        rw [← Finset.sum_mul_sum, nonarchimedean_sum_bound_field_jacobian_criterion_main_2 o fun _ => 1, nonarchimedean_sum_bound_field_jacobian_criterion_main_2 o fun j => (j : ℝ) + 1, hT]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        nlinarith [mul_nonneg (sq_nonneg ((o : ℕ) : ℝ)) (sub_nonneg.2 h)]

end entropy_decomposition_determinant.measure_minkowski_constructions.indicator_weight_kernel_identities
