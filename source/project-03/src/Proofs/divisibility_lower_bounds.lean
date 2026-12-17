import Proofs.root_height_complexity_bound

namespace bounded_height_framework.D

theorem divisibility_lower_bounds (c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) ∧
    Q ≤ combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) ∧
    (matrix_divisibility_implies_subspace_preservation a N d + shifted_cl_index a N d) * (c1 a N d + 1) ≤ combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) ∧
    2 * (2 * bound_intermediate a N + 1) * c1 a N d ≤ combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) := by
  unfold combined_degree_bound_root_height_bounds_3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * (J₀ + Q + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (matrix_divisibility_implies_subspace_preservation a N d + shifted_cl_index a N d) * (c1 a N d + 1) ≤ (matrix_divisibility_implies_subspace_preservation a N d + shifted_cl_index a N d + 1) * (c1 a N d + 1) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = (c1 a N d + 1) * (matrix_divisibility_implies_subspace_preservation a N d + shifted_cl_index a N d + 1) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * bound_intermediate a N + 1) * c1 a N d ≤ (c1 a N d + 1) * (4 * bound_intermediate a N + 4) := by nlinarith
      _ = (c1 a N d + 1) * 1 * (4 * bound_intermediate a N + 4) * 1 := by ring
      _ ≤ _ := by gcongr <;> omega

theorem max_bound_lower_estimate {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * bound_scaled_by_degree a N d ∧ 1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * bound_scaled_by_degree a N d := by
  unfold bound_scaled_by_degree bound_upper_root_height_bounds_3
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hP : 100 * (a * N ^ 2) + 5 ≤ bound_intermediate a N + 100 * a ^ 2 * N ^ 4 + 5 := by nlinarith
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have defect_bound_2 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (bound_intermediate a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ d * (2 * (d + 1) * (bound_intermediate a N + 100 * a ^ 2 * N ^ 4 + 5)) := Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (bound_intermediate a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ hP
      _ ≤ 10 * max a d * (2 * (d + 1) * (bound_intermediate a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem auxiliary_inequality_system_application (c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index : ℕ → ℕ → ℕ → ℕ) : auxiliary_inequality_system c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index := by
  intro a N d J₀ Q ha hN hd X h lx lE hX h_det_norm_lower_bound hlo bound_monotone_exponent h_log_bound_3
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv, bounded_isotropic_set_cardinality⟩ := divisibility_lower_bounds c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d J₀ Q
  obtain ⟨s1, s2⟩ := max_bound_lower_estimate ha hN hd
  have h_log_height_nonneg_4 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) → (u : ℝ) * X < h := fun u hu =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) h_log_height_nonneg_4) h_det_norm_lower_bound
  have e1 := below _ ceiling_quotient_formula
  have e2 := below _ degree_formula_local_embedding_approximation
  have eval_rename_sum_inr_eq_aeval_map := below _ unit_shift_lemma
  have bounded_rational_projection_from_linear_map := below _ pair_four_eq_neg_2
  have bounded_height_and_index_main_implication := below _ pair_five_eq_inv
  have nonzero_weight_existence_main_implication_chains_2 := below _ bounded_isotropic_set_cardinality
  push_cast at e1 e2 eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2
  have integrality_from_condition : 10 * a ≤ 10 * max a d := by have := le_max_left a d; omega
  have h_half_dim : 10 * d ≤ 10 * max a d := by have := le_max_right a d; omega
  have h_k_pos : 0 < bound_scaled_by_degree a N d := by unfold bound_scaled_by_degree bound_upper_root_height_bounds_3; positivity
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ (d : ℝ) * (bound_scaled_by_degree a N d : ℝ) := by exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤ ((10 * max a d : ℕ) : ℝ) * (bound_scaled_by_degree a N d : ℝ) := by
    exact_mod_cast s2
  have h_integrality_cast : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast integrality_from_condition
  have h_ten_d_le : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast h_half_dim
  have valuation_subalgebra_aeval : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have reindex_multiset_element : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have transition_matrix_existence : (0 : ℝ) < (bound_scaled_by_degree a N d : ℝ) := by exact_mod_cast h_k_pos
  have hn1 : ((bound_intermediate a N + 1 : ℕ) : ℝ) = (bound_intermediate a N : ℝ) + 1 := by push_cast; ring
  rw [hn1]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (bound_scaled_by_degree a N d : ℝ)
  set n : ℝ := (bound_intermediate a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := Nat.cast_nonneg _
  have cx_nonneg : 0 ≤ c * X := mul_nonneg hc0 h_log_height_nonneg_4
  have c_le_x : c * X + X < h := by linarith
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have m_ge_ten : 10 ≤ m := by linarith
  have left_kernel_of_one_minus_eps : 0 < m * h := mul_pos (by linarith) height_bound_with_discriminant_height_and_lattice_definitions
  have h_house_bound_m : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right m_ge_ten height_bound_with_discriminant_height_and_lattice_definitions.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨left_kernel_of_one_minus_eps, ?_, ?_, ?_, div_nonneg (by linarith) left_kernel_of_one_minus_eps.le, div_mul_cancel₀ _ left_kernel_of_one_minus_eps.ne', ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · linarith
  · linarith
  · rw [div_le_iff₀ left_kernel_of_one_minus_eps]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ left_kernel_of_one_minus_eps]
    have := mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a)
    have := mul_le_mul_of_nonneg_right h_integrality_cast height_bound_with_discriminant_height_and_lattice_definitions.le
    linarith
  · have := mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d)
    have := mul_le_mul_of_nonneg_right h_ten_d_le height_bound_with_discriminant_height_and_lattice_definitions.le
    linarith
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx := mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h := mul_le_mul_of_nonneg_left nonzero_weight_existence_main_implication_chains_2.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have graded_eigenvector_fixed : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ transition_matrix_existence left_kernel_of_one_minus_eps]
      have := mul_le_mul_of_nonneg_right key transition_matrix_existence.le
      have := mul_le_mul_of_nonneg_right r1 height_bound_with_discriminant_height_and_lattice_definitions.le
      linarith
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((matrix_divisibility_implies_subspace_preservation a N d : ℝ) + shifted_cl_index a N d) * (1 + c * X) ≤ ((matrix_divisibility_implies_subspace_preservation a N d : ℝ) + shifted_cl_index a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤ (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    have parametric_hypotheses_imply_cardinality_bound := mul_le_mul_of_nonneg_right r2 height_bound_with_discriminant_height_and_lattice_definitions.le
    linarith

end bounded_height_framework.D
