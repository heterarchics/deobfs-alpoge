module
public import Proofs.diophantine_approx_bounds_2

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem existence_of_parameters_result : existence_of_parameters_diophantine_approximation_bounds_3 := by
  intro d t hd κ hκ _
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = 2 * delta_n_linear_bound d t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = d + ν + 2 := ⟨_, rfl⟩
  have h_nu_prop : (ν : ℝ) = 2 * (3 * (d : ℝ) + 4) * ((t : ℝ) + 1) := by
    rw [hν]; simp only [delta_n_linear_bound]; push_cast; ring
  have h13 : 13 ≤ (3 * d + 4) * (t + 1) := by nlinarith [Nat.zero_le (d * t)]
  have nu_lower_bound : 26 ≤ ν := by rw [hν]; simp only [delta_n_linear_bound]; omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_nonneg _
  have pfaffian_as_determinant_of_submatrix : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  have theorem_aux : Real.sqrt (2 * (d : ℝ)) ≤ 2 * d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1⌉₊ := ⟨_, rfl⟩
  have fourier_parity : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 ≤ E := by rw [hE]; exact Nat.le_ceil _
  have implies_euclidean_plane : (E : ℝ) < Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 + 1 :=
    by rw [hE]; exact Nat.ceil_lt_add_one (by positivity)
  have lie_adj_intertwining : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) ≤ 2 * d * ((ν : ℝ) + 1 / 2) :=
    mul_le_mul_of_nonneg_right theorem_aux (by positivity)
  have h_sym : E ≤ 2 * d * (ν + 1) + 2 := by
    have : (E : ℝ) ≤ ((2 * d * (ν + 1) + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have coeff_map_2 : 3 ≤ A := by omega
  have normalized_cross_term : d + 2 ≤ A := by omega
  have subalgebra_le_e : 2 * d * (ν + 1) + 2 ≤ 2 * A ^ 2 := by rw [hA]; nlinarith
  have pow_two_le_three : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_pow_le_pow_3 : 3 * A ^ 3 ≤ A ^ 4 := by rw [pow_succ A 3, mul_comm 3]; exact Nat.mul_le_mul_left _ coeff_map_2
  have pow_four_le_eight : A ^ 4 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have pow_five_le_pow_eight : A ^ 5 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have cone_height_bound : A ^ 3 + E ≤ A ^ 8 := by omega
  have hk : complexity_threshold_value 2 d t = (complexity_base_n 2 d t ^ 2 + 1) * (aux_final 2 d t + A ^ 8 + 1) + 2 * complexity_base_n 2 d t ^ 2 + 7 := by
    subst hA; subst hν; rfl
  have truncated_lemma : A ^ 8 + 1 ≤ complexity_threshold_value 2 d t := by
    have : aux_final 2 d t + A ^ 8 + 1 ≤ (complexity_base_n 2 d t ^ 2 + 1) * (aux_final 2 d t + A ^ 8 + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have h_k_le_card : (complexity_base_n 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ complexity_threshold_value 2 d t := by
    have : (complexity_base_n 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ (complexity_base_n 2 d t ^ 2 + 1) * (aux_final 2 d t + A ^ 8 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have h_complexity_bound_3 : 2 * complexity_base_n 2 d t ^ 2 + 7 ≤ complexity_threshold_value 2 d t := by omega
  have h_cubic_bound_13 : 8 * d * (d + 1) ≤ A ^ 3 := by
    have h1 : 8 * d * (d + 1) ≤ A * A * A :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rw [pow_succ, pow_two]; exact h1
  have four_le_pow_d : 4 * (d + 2) ≤ A ^ 3 := by
    have : 4 * (d + 2) ≤ A * A := Nat.mul_le_mul (by omega) normalized_cross_term
    rw [← pow_two] at this; omega
  have h_degree_eq_8 : d * (ν - 1) ≤ A ^ 3 := by
    have : d * (ν - 1) ≤ A * A := Nat.mul_le_mul (by omega) (by omega)
    rw [← pow_two] at this; omega
  have hr : complexity_base_n 2 d t = 2 * 2 * (d + 1) * (t + 1) := rfl
  have norm_inv_two_real_le_one : 2 ≤ complexity_base_n 2 d t := by rw [hr]; nlinarith [Nat.zero_le (d * t)]
  have transition_matrix_existence : (0 : ℝ) < (complexity_threshold_value 2 d t : ℝ) := by exact_mod_cast (show 0 < complexity_threshold_value 2 d t by omega)
  have tk_plus_one_le : 4 * ((d : ℝ) + 2) / (complexity_threshold_value 2 d t : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 4 * (d + 2) ≤ complexity_threshold_value 2 d t by omega)) transition_matrix_existence.le
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h_degree_varpi_bound : 6 * (d : ℝ) + 6 ≤ 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) := by
    have e1 : 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) = 2 * (3 * (d : ℝ) + 4) - 2 / ((t : ℝ) + 1) := by
      rw [h_nu_prop]; field_simp <;> ring
    have e2 : 2 / ((t : ℝ) + 1) ≤ 2 := div_le_self (by norm_num) (by have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith)
    rw [e1]; linarith
  have h_nu_bound_3 : (0 : ℝ) ≤ (ν : ℝ) - 2 := by
    have : (26 : ℝ) ≤ ν := by exact_mod_cast nu_lower_bound
    linarith
  have hκν : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) - 2) ≤ κ * ((ν : ℝ) - 2) :=
    mul_le_mul_of_nonneg_right hκ h_nu_bound_3
  have sieve_nonzero_cond : (E : ℝ) + 3 + 4 * ((d : ℝ) + 2) / (complexity_threshold_value 2 d t : ℝ) ≤
      (κ + 1 / ((t : ℝ) + 1)) * ((ν : ℝ) - 2) := by
    linarith
  have beta_is_root : 2 * (2 : ℝ) * ((d : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) * (complexity_base_n 2 d t : ℝ) := by
    have key : ∀ X : ℝ, X ≤ 1 / ((t : ℝ) + 1) * (X * ((t : ℝ) + 1)) := fun X => by
      rw [mul_comm X, ← mul_assoc, one_div_mul_cancel hT.ne', one_mul]
    have h4 := key (4 * ((d : ℝ) + 1))
    rw [hr]; push_cast; linarith
  refine ⟨1, E, ν, ?_, by omega, ?_, le_trans h_cubic_bound_13 (by omega), fourier_parity⟩
  swap
  · rw [← hA]; omega
  rw [← hA]
  unfold parameter_constraints_diophantine_approximation_bounds_3_4
  refine ⟨le_rfl, by omega, by omega, by norm_num, by omega, by omega, by omega, by omega, h_complexity_bound_3, h_k_le_card,
    le_trans h_degree_eq_8 (by omega),
    norm_inv_two_real_le_one, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast beta_is_root
  · have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
    linarith
  · exact_mod_cast sieve_nonzero_cond

end bounded_height_framework.diophantine_approximation_bounds_2
