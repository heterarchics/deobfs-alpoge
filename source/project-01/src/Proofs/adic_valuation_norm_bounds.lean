import Proofs.filtration_height_bounds_2

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2.filtration_height_bounds
open NumberField

private theorem log_height_mul_le_add_gaussian_theta_transformations_3 (a b : ℤ) : bounded_height_framework_2.iterate_F_R (a * b) ≤ bounded_height_framework_2.iterate_F_R a + bounded_height_framework_2.iterate_F_R b := by
  unfold bounded_height_framework_2.iterate_F_R
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem ideal_norm_mul_le {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    mean_log_abs_norm (x * y) ≤ mean_log_abs_norm x + mean_log_abs_norm y := by
  unfold mean_log_abs_norm
  rw [map_mul, ← add_div]
  gcongr
  exact log_height_mul_le_add_gaussian_theta_transformations_3 _ _

private theorem ideal_norm_finset_prod_le_sum {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α] (t : Finset α)
    (f : α → 𝓞 F) : mean_log_abs_norm (∏ i ∈ t, f i) ≤ ∑ i ∈ t, mean_log_abs_norm (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [mean_log_abs_norm, bounded_height_framework_2.iterate_F_R]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (ideal_norm_mul_le _ _).trans (add_le_add le_rfl ih)

private theorem discriminant_equals_eight_k_squared (k : ℕ) : (degree_bound_sq_filtration_height_bounds k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [degree_bound_sq_filtration_height_bounds]

theorem auxiliary_construction_property_filtration_height_bounds_3 : auxiliary_construction_property_filtration_height_bounds_2 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk left_kernel_of_one_minus_eps hL h_recursive_bound hM h_main_4 hm
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_k_pos : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, h_n⟩ := h_recursive_bound j hj
    obtain ⟨-, h_u_exists_4, nonvanishing_log_representation, -⟩ := hm ⟨j, hj⟩
    have existence_special_eigenvector : triple_sum_elim z U V (variable_index_map_filtration_height_bounds u s j) = U ⟨j, hj⟩ := by simp [variable_index_map_filtration_height_bounds, hj, triple_sum_elim]
    rw [existence_special_eigenvector]
    refine ⟨?_, h_u_exists_4, div_nonneg hγ zero_le_two, ?_⟩
    · unfold degree_bound_sq_filtration_height_bounds
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (mean_log_abs_norm (U ⟨j, hj⟩) / J) := by
        refine h_n.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (mean_log_abs_norm (U ⟨j, hj⟩) / (2 * J)) = g j * (mean_log_abs_norm (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [discriminant_equals_eight_k_squared, h3]
      linarith
  · have hsum : ∑ j, mean_log_abs_norm (m j) ≤ J := by
      calc ∑ j, mean_log_abs_norm (m j) ≤ ∑ _j : Fin s, Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2) := by simp
        _ ≤ J := by
          by_cases l_pos : 0 ≤ Real.log (9 * number_field_height_bound_filtration_height_bounds F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) l_pos).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc mean_log_abs_norm (M * ∏ j, m j) ≤ mean_log_abs_norm M + ∑ j, mean_log_abs_norm (m j) :=
          (ideal_norm_mul_le _ _).trans (add_le_add le_rfl (ideal_norm_finset_prod_le_sum _ _))
      _ ≤ k * J + J := add_le_add h_main_4 hsum
      _ ≤ (degree_bound_sq_filtration_height_bounds k : ℝ) * (2 * J) := by
        rw [discriminant_equals_eight_k_squared]
        nlinarith [mul_nonneg (sub_nonneg.2 from_membership) left_kernel_of_one_minus_eps.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 from_membership) (sub_nonneg.2 from_membership)) left_kernel_of_one_minus_eps.le]

end bounded_height_framework_2.algebraic_number_theory_minkowski.diophantine_approximation_main_2.filtration_height_bounds
