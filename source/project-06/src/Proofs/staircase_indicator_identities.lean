module

public import Proofs.staircase_indicator_bound

@[expose] public section

open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.indicator_weight_kernel_identities

variable {n : ℕ} (o : Fin n)

theorem indicator_dot_product_indicator_weight_kernel_identities (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (transformed_vector_eisenstein_series_modular_forms o t j : ℝ) * f j = t * f o := by
  simp [transformed_vector_eisenstein_series_modular_forms, apply_ite NNReal.toReal]

theorem indicator_coefficient_formula (t : ℝ≥0) (l : ℕ) : tag_of (transformed_vector_eisenstein_series_modular_forms o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [tag_of, Finset.sum_eq_single o (fun j _ hj => by simp [transformed_vector_eisenstein_series_modular_forms, hj]) (by simp)]
  simp [transformed_vector_eisenstein_series_modular_forms]

theorem cumulative_sum_recurrence (i : ℕ) : staircase_indicator o (i + 1) = staircase_indicator o i + transformed_vector_eisenstein_series_modular_forms o 1 := by
  funext j
  simp only [staircase_indicator, transformed_vector_eisenstein_series_modular_forms, Pi.add_apply]
  split_ifs <;> simp

theorem cumulative_sum_vanishes_beyond_o (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : tag_of (staircase_indicator o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [staircase_indicator, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | rfl

theorem difference_is_indicator (i : ℕ) (j : Fin n) : (staircase_indicator o i j : ℝ) - transformed_vector_eisenstein_series_modular_forms o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [staircase_indicator, transformed_vector_eisenstein_series_modular_forms, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

private theorem nonarchimedean_sum_bound_field_jacobian_criterion_main_2 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem double_sum_bound_indicator_weight_kernel_identities (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((staircase_indicator o i j : ℝ) - transformed_vector_eisenstein_series_modular_forms o i j) * (staircase_indicator o i j' - transformed_vector_eisenstein_series_modular_forms o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((staircase_indicator o i j : ℝ) - transformed_vector_eisenstein_series_modular_forms o i j) * (staircase_indicator o i j' - transformed_vector_eisenstein_series_modular_forms o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← nonarchimedean_sum_bound_field_jacobian_criterion_main_2]
    simp only [difference_is_indicator]
    split_ifs <;> simp
  simp only [inner]
  rw [nonarchimedean_sum_bound_field_jacobian_criterion_main_2 o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), sum_min_plus_one_formula_measure_minkowski_constructions_2]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.indicator_weight_kernel_identities
