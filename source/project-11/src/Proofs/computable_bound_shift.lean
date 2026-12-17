import Proofs.height_product_formulation
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

theorem computable_bound_family_shifted {A : ℕ → ℕ → ℕ → ℕ} (hS : uniform_height_bound_height_and_lattice_definitions_3 A) (hSP : sum_zero_vector_height_bound_height_and_lattice_definitions_3)
    (hT : height_drop_coordinate_bound_height_and_lattice_definitions) (h0 : discriminant_log_identity_statement) (h_log_norm_identity : some_nonnegativity_property) : computable_bound_family (bound_A_shifted A) := by
  intro n d t hn K _ _ hd x hsum norm_sq_le_bound
  obtain ⟨T, h_infinite_place, main_upper_bound_expression, hfr, hN1, h_sum_split⟩ := hSP K n hn x hsum norm_sq_le_bound
  obtain ⟨h_decomp_3, h_cont_diff_sq_norm⟩ := hT K n (by omega) x hsum norm_sq_le_bound
  obtain ⟨_, hD0, h_bound_13, _⟩ := h_log_norm_identity K n 0 (fun _ => 0) T
  have finrank_pos_2 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have h_place_height_nonneg : 0 ≤ normalized_place_height x := by rw [← hN1]; positivity
  have h_alg_indep_apply : height_bound_with_discriminant_height_and_lattice_definitions (unit_vector_matrix (K := K) n) = 1 + Real.log |(discr K : ℝ)| := h0 K n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h_log_nonneg_15 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have log_le_log_height : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hcast : (bound_A_shifted A n d t : ℝ) = (A n d ((t + 1) * (n.choose 2 + 1)) : ℝ) + 2 * n * n := by
    simp only [bound_A_shifted]; push_cast; ring
  rw [hcast, ← hN1]
  set t' : ℕ := (t + 1) * (n.choose 2 + 1) with ht'
  have ha0 : (0 : ℝ) ≤ (A n d t' : ℝ) := Nat.cast_nonneg _
  have one_le_log_discr : (1 : ℝ) ≤ 1 + Real.log |(discr K : ℝ)| := by linarith
  have corollary_Q : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have valuation_bound_submodule_2 : 0 ≤ Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ) := by positivity
  have hnn : (n : ℝ) * n ≤ (n : ℝ) * n * (1 + Real.log |(discr K : ℝ)|) :=
    le_mul_of_one_le_right (by positivity) one_le_log_discr
  have log_height_bound_6 : (n : ℝ) * Real.log n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left log_le_log_height (by positivity)
  have hright : 0 ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * (Real.log (product_abs_norms_finite_places T) / (Module.finrank
      ℚ K : ℝ)) :=
    by positivity
  have hom_component_ne_zero : 0 ≤ (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) := by positivity
  have h_log_nonneg_6 : (0 : ℝ) ≤ n * Real.log n := by positivity
  by_cases h_det_norm_lower_bound : (A n d t' : ℝ) * height_bound_with_discriminant_height_and_lattice_definitions (unit_vector_matrix (K := K) n) < degree_weight_finsupp (fun j : Fin n => x j.succ)
  · have key := hS n d t' hn K hd x hsum norm_sq_le_bound h_det_norm_lower_bound T h_infinite_place main_upper_bound_expression hfr
    have he'0 : (0 : ℝ) ≤ 1 / ((t' : ℝ) + 1) := by positivity
    have hmono : ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * degree_weight_finsupp (fun j : Fin n => x j.succ) ≤
        ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * degree_weight_finsupp x := mul_le_mul_of_nonneg_left h_decomp_3 (by positivity)
    have reduce_polynomial_identity_to_S : ((n : ℝ) + 1) * degree_weight_finsupp x - n * Real.log n ≤ ((n : ℝ) + 1 / ((t' : ℝ) + 1)) * degree_weight_finsupp x +
        (n.choose 2 : ℝ) * (Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ)) := by linarith
    have h_t_exists_2 : (1 : ℝ) ≤ t' := by
      have : 1 ≤ t' := by rw [ht']; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact_mod_cast this
    have hinv : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) = 1 := by field_simp
    have inv_mul_cancel_2 : ((t' : ℝ) + 1) * (1 / ((t' : ℝ) + 1)) * degree_weight_finsupp x = degree_weight_finsupp x := by rw [hinv, one_mul]
    have hmul := mul_le_mul_of_nonneg_left reduce_polynomial_identity_to_S (by positivity : (0 : ℝ) ≤ (t' : ℝ) + 1)
    have log_bound : (t' : ℝ) * degree_weight_finsupp x ≤ ((t' : ℝ) + 1) * ((n.choose 2 : ℝ) *
        (Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ))) + ((t' : ℝ) + 1) * (n * Real.log n) := by
      linarith
    have hte : (t' : ℝ) * (1 / ((t : ℝ) + 1)) = (n.choose 2 : ℝ) + 1 := by
      rw [ht']; push_cast; field_simp
    have hb1 : ((t' : ℝ) + 1) * (n.choose 2 : ℝ) ≤ (t' : ℝ) * ((n.choose 2 : ℝ) + 1 / ((t : ℝ) +
        1)) := by
      linarith
    have h1 := mul_le_mul_of_nonneg_right hb1 valuation_bound_submodule_2
    have h3 := mul_le_mul_of_nonneg_right h_t_exists_2 h_log_nonneg_6
    have hfin : (t' : ℝ) * degree_weight_finsupp x ≤ (t' : ℝ) * (((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n)) := by
      linarith
    have hh' : degree_weight_finsupp x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) *
        (Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ)) + 2 * (n * Real.log n) :=
      le_of_mul_le_mul_left hfin (by linarith)
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith
  · push_neg at h_det_norm_lower_bound
    rw [h_alg_indep_apply] at h_det_norm_lower_bound
    have hn2 : (n : ℝ) ≤ n * n := le_mul_of_one_le_right (by positivity) hn1
    have : ((A n d t' : ℝ) + 2 * n * n) * (1 + Real.log |(discr K : ℝ)|) =
        (A n d t' : ℝ) * (1 + Real.log |(discr K : ℝ)|) + 2 * ((n : ℝ) * n * (1 + Real.log |(discr
            K : ℝ)|)) := by
      ring
    linarith

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
