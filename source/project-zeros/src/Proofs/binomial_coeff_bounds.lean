module

public import Proofs.crt_zmod_combination

@[expose] public section

open scoped BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence.binomial_coefficient_bounds

theorem binomial_is_unit {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (cone_evaluation_bounds.binomial_lower_triangular_matrix r s) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
  · simp [cone_evaluation_bounds.binomial_lower_triangular_matrix]
  · intro i l hli
    simp [cone_evaluation_bounds.binomial_lower_triangular_matrix, Nat.choose_eq_zero_of_lt (show (l : ℕ) < i from hli)]

theorem binomial_int_cast_compat {R : Type*} [CommRing R] (r : ℕ) (v : ℤ) :
    (cone_evaluation_bounds.binomial_lower_triangular_matrix r v).map (Int.cast : ℤ → R) = cone_evaluation_bounds.binomial_lower_triangular_matrix r (v : R) := by
  ext i l
  simp [cone_evaluation_bounds.binomial_lower_triangular_matrix]

theorem binomial_bijective_finite_ring {R : Type*} [CommRing R] [Finite R] (r : ℕ) (s : R) :
    Function.Bijective (cone_evaluation_bounds.binomial_power_matrix (r := r) s) := by
  have hs : Function.Surjective (cone_evaluation_bounds.binomial_lower_triangular_matrix r s).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (binomial_is_unit r s)
  exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩

theorem binomial_matrix_coefficient_bound (r : ℕ) {v : ℤ} (boolean_component_weight : 1 ≤ v ∧ v ≤ 3) (i l : Fin (r + 1)) :
    |cone_evaluation_bounds.binomial_lower_triangular_matrix r v i l| ≤ 4 ^ r := by
  simp only [cone_evaluation_bounds.binomial_lower_triangular_matrix]
  rw [abs_mul, abs_pow, Nat.abs_cast, abs_of_pos (by omega : (0 : ℤ) < v)]
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.1 l.2
  by_cases zero_set_degree_bound_degree_bounds_and_linear_dependence : (i : ℕ) ≤ l
  · have hsum : (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) ≤ 4 ^ (l : ℕ) := by
      have h := add_pow (1 : ℤ) 3 (l : ℕ)
      norm_num at h
      rw [h]
      have := Finset.single_le_sum (f := fun m => 3 ^ ((l : ℕ) - m) * (((l : ℕ).choose m : ℕ) : ℤ))
        (s := Finset.range ((l : ℕ) + 1)) (fun m _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le zero_set_degree_bound_degree_bounds_and_linear_dependence))
      simpa [mul_comm] using this
    calc (((l : ℕ).choose i : ℕ) : ℤ) * v ^ ((l : ℕ) - i) ≤ (((l : ℕ).choose i : ℕ) : ℤ) * 3 ^ ((l : ℕ) - i) := by
          gcongr
          all_goals omega
      _ ≤ 4 ^ (l : ℕ) := hsum
      _ ≤ 4 ^ r := pow_le_pow_right₀ (by norm_num) hl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem sum_abs_coeff_bound_binomial_coefficient_bounds_3 (r : ℕ) {v : ℤ} (boolean_component_weight : 1 ≤ v ∧ v ≤ 3) (i : Fin (r + 1)) :
    ∑ l, ((|cone_evaluation_bounds.binomial_lower_triangular_matrix r v i l| : ℤ) : ℝ) ≤ (r + 1) * 4 ^ r := by
  calc ∑ l, ((|cone_evaluation_bounds.binomial_lower_triangular_matrix r v i l| : ℤ) : ℝ) ≤ ∑ _l : Fin (r + 1), (4 : ℝ) ^ r :=
        Finset.sum_le_sum fun l _ => by exact_mod_cast binomial_matrix_coefficient_bound r boolean_component_weight i l
    _ = (r + 1) * 4 ^ r := by simp

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence.binomial_coefficient_bounds
