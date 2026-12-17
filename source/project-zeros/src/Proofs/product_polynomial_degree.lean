module

public import Proofs.evaluation_subspace_matrix
public import Proofs.house_bound_infrastructure
public import Proofs.matrix_submodule_monotonicity

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.submodule_decomposition

open entropy_decomposition_determinant additive_combinatorics_sieve additive_combinatorics_sieve.Field normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2

namespace product_polynomial_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

def full_product_polynomial (E : h.matrix_family_structure k) : L[X] := ∏ v, matrix_step_filtration_foundations.matrix_row_to_poly (E.g v) 0

def partial_product_polynomial (E : h.matrix_family_structure k) (v : Fin k) : L[X] := ∏ w ∈ Finset.univ.erase v, matrix_step_filtration_foundations.matrix_row_to_poly (E.g w) 0

theorem full_product_factors_as_partial_times_factor (E : h.matrix_family_structure k) (v : Fin k) : full_product_polynomial E = matrix_step_filtration_foundations.matrix_row_to_poly (E.g v) 0 * partial_product_polynomial E v :=
  (Finset.mul_prod_erase Finset.univ (fun w => matrix_step_filtration_foundations.matrix_row_to_poly (E.g w) 0) (Finset.mem_univ v)).symm

theorem full_product_degree_bound (E : h.matrix_family_structure k) : (full_product_polynomial E).natDegree ≤ k := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ v, (matrix_step_filtration_foundations.matrix_row_to_poly (E.g v) 0).natDegree ≤ ∑ _v : Fin k, 1 :=
        Finset.sum_le_sum fun v _ => matrix_step_filtration_foundations.charpoly_coeff_vector_truncation.matrix_column_poly_degree_le_one _ 0
    _ = k := by simp

theorem partial_product_power_degree_bound (E : h.matrix_family_structure k) (v : Fin k) (c : ℕ) : (partial_product_polynomial E v ^ c).natDegree ≤ c * (k - 1) := by
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left c ?_)
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ w ∈ Finset.univ.erase v, (matrix_step_filtration_foundations.matrix_row_to_poly (E.g w) 0).natDegree ≤ ∑ _w ∈ Finset.univ.erase v, 1 :=
        Finset.sum_le_sum fun w _ => matrix_step_filtration_foundations.charpoly_coeff_vector_truncation.matrix_column_poly_degree_le_one _ 0
    _ = k - 1 := by simp [Finset.card_erase_of_mem]

theorem natDegree_le_r (E : h.matrix_family_structure k) (j m : ℕ) : (full_product_polynomial E ^ j * X ^ m).natDegree ≤ k * j + m :=
  natDegree_mul_le.trans (add_le_add ((natDegree_pow_le.trans (Nat.mul_le_mul_left j (full_product_degree_bound E))).trans
    (le_of_eq (mul_comm j k))) (natDegree_X_pow_le m))

theorem constant_coeff_nonzero_product_polynomial_bounds (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) : (full_product_polynomial E).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, full_product_polynomial, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have := h₀.2 v
  simpa [matrix_step_filtration_foundations.matrix_row_to_poly, matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def] using this

theorem map_eval_eq_apply (E : h.matrix_family_structure k) (v : Fin k) : (cross_rel E v).map (algebraMap (𝓞 L) L) = matrix_step_filtration_foundations.matrix_row_to_poly (E.g v) 0 := by
  rw [cross_rel, matrix_step_filtration_foundations.charpoly_coeff_vector_truncation.row_map_commute, E.cast v]

theorem toF_companion_matrix_eq (E : h.matrix_family_structure k) (b : ℕ) : (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) =
    matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.pi_indexed_submodule (fun m : Fin (matrix_dim k b) => full_product_polynomial E ^ ((matrix_dim k b - 1 - m) / k) * X ^ (m : ℕ)) (matrix_dim k b) := by
  ext r m
  simp only [toF, Matrix.map_apply, power_product_matrix, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.pi_indexed_submodule]
  rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X,
    theta_element, Polynomial.map_prod]
  simp only [map_eval_eq_apply]
  rfl

def sig (k b : ℕ) : Fin (k * b) ⊕ (Fin (matrix_dim k b) ⊕ Fin (k * b)) ≃ Fin (matrix_dim k (2 * b)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans (finSumFinEquiv.trans (finCongr (by unfold matrix_dim; ring)))

theorem sig_inl_coeq {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inl m) : ℕ) = m := by simp [sig]

theorem sig_inr_inl_coeq {b : ℕ} (m : Fin (matrix_dim k b)) : (sig k b (Sum.inr (Sum.inl m)) : ℕ) = k * b + m := by simp [sig]

theorem sig_inr_inr_coeq {b : ℕ} (m : Fin (k * b)) : (sig k b (Sum.inr (Sum.inr m)) : ℕ) = k * b + (matrix_dim k b + m) := by
  simp [sig]

def left_block (E : h.matrix_family_structure k) (b : ℕ) : Matrix (Fin (matrix_dim k (2 * b))) (Fin (k * b)) L :=
  (toF (power_product_matrix E (2 * b))).submatrix id fun m => sig k b (Sum.inl m)

def toColMatrix (E : h.matrix_family_structure k) (b : ℕ) : Matrix (Fin (matrix_dim k (2 * b))) (Fin (matrix_dim k b)) L :=
  (toF (power_product_matrix E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inl m))

def right_block (E : h.matrix_family_structure k) (b : ℕ) : Matrix (Fin (matrix_dim k (2 * b))) (Fin (k * b)) L :=
  (toF (power_product_matrix E (2 * b))).submatrix id fun m => sig k b (Sum.inr (Sum.inr m))

theorem block_decomposition (E : h.matrix_family_structure k) (b : ℕ) (y : Fin (k * b) ⊕ (Fin (matrix_dim k b) ⊕ Fin (k * b)) → h.W.M.W) :
    base_tag_true h.W.M.W (toF (power_product_matrix E (2 * b)) : Matrix (Fin (matrix_dim k (2 * b))) (Fin (matrix_dim k (2 * b))) L) (y ∘ (sig k b).symm) =
      base_tag_true h.W.M.W (left_block E b) (fun m => y (Sum.inl m)) + (base_tag_true h.W.M.W (toColMatrix E b) (fun m => y (Sum.inr (Sum.inl m))) +
        base_tag_true h.W.M.W (right_block E b) (fun m => y (Sum.inr (Sum.inr m)))) := by
  funext r
  simp only [Pi.add_apply, mulVec_apply_x, left_block, toColMatrix, right_block, Matrix.submatrix_apply, id]
  rw [← Equiv.sum_comp (sig k b), Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem eq_two_mul (k b : ℕ) : matrix_dim k b = 2 * (k * b) := by unfold matrix_dim; ring

theorem double_eq_four_mul (k b : ℕ) : matrix_dim k (2 * b) = 4 * (k * b) := by unfold matrix_dim; ring

theorem left_block_factorization (E : h.matrix_family_structure k) (hk : 0 < k) (b : ℕ) :
    left_block E b = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (full_product_polynomial E ^ (3 * b)) (k * b) (matrix_dim k (2 * b)) *
      matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.pi_indexed_submodule (fun m : Fin (k * b) => full_product_polynomial E ^ ((matrix_dim k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ))
        (k * b) := by
  have total_coeff_degree : ∀ m : Fin (k * b),
      (full_product_polynomial E ^ ((matrix_dim k (2 * b) - 1 - m) / k - 3 * b) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (natDegree_le_r E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (matrix_dim k (2 * b) - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    rw [mul_tsub]
    rw [double_eq_four_mul] at h1 ⊢
    generalize (m : ℕ) = mv at h1 hm ⊢
    have eval_rename_sum_inr_eq_aeval_map : k * (3 * b) = 3 * (k * b) := by ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    generalize k * ((4 * (k * b) - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_mul_coeff_compat _ total_coeff_degree]
  ext r m
  simp only [left_block, Matrix.submatrix_apply, id, toF_companion_matrix_eq, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.pi_indexed_submodule, sig_inl_coeq]
  congr 1
  have h3 : 3 * b ≤ (matrix_dim k (2 * b) - 1 - m) / k := by
    rw [Nat.le_div_iff_mul_le hk, double_eq_four_mul]
    have hm : (m : ℕ) < k * b := m.2
    have eval_rename_sum_inr_eq_aeval_map : 3 * b * k = 3 * (k * b) := by ring
    rw [eval_rename_sum_inr_eq_aeval_map]
    generalize (m : ℕ) = mv at hm ⊢
    generalize k * b = K at hm ⊢
    omega
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h3]

theorem middle_block_factorization (E : h.matrix_family_structure k) (hk : 0 < k) (b : ℕ) :
    toColMatrix E b = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (full_product_polynomial E ^ b * X ^ (k * b)) (matrix_dim k b) (matrix_dim k (2 * b)) *
      (toF (power_product_matrix E b) : Matrix (Fin (matrix_dim k b)) (Fin (matrix_dim k b)) L) := by
  have total_coeff_degree : ∀ m : Fin (matrix_dim k b), (full_product_polynomial E ^ ((matrix_dim k b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < matrix_dim k b := by
    intro m
    refine (natDegree_le_r E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (matrix_dim k b - 1 - m) k
    have hm := m.2
    generalize k * ((matrix_dim k b - 1 - (m : ℕ)) / k) = A at h1 ⊢
    omega
  rw [toF_companion_matrix_eq E b, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_mul_coeff_compat _ total_coeff_degree]
  ext r m
  simp only [toColMatrix, Matrix.submatrix_apply, id, toF_companion_matrix_eq, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.pi_indexed_submodule, sig_inr_inl_coeq]
  congr 1
  have hj : (matrix_dim k (2 * b) - 1 - (k * b + (m : ℕ))) / k = b + (matrix_dim k b - 1 - m) / k := by
    have e1 : matrix_dim k (2 * b) - 1 - (k * b + (m : ℕ)) = (matrix_dim k b - 1 - m) + k * b := by
      have hm : (m : ℕ) < matrix_dim k b := m.2
      generalize (m : ℕ) = mv at hm ⊢
      rw [eq_two_mul] at hm
      rw [double_eq_four_mul, eq_two_mul]
      generalize k * b = K at hm ⊢
      omega
    rw [e1, Nat.add_mul_div_left _ _ hk, add_comm]
  rw [hj, pow_add, pow_add]
  ring

theorem right_block_factorization (E : h.matrix_family_structure k) (hk : 0 < k) (b : ℕ) :
    right_block E b = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((X : L[X]) ^ (3 * (k * b))) (k * b) (matrix_dim k (2 * b)) *
      matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.pi_indexed_submodule (fun m : Fin (k * b) => full_product_polynomial E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b) := by
  have total_coeff_degree : ∀ m : Fin (k * b), (full_product_polynomial E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)).natDegree < k * b := by
    intro m
    refine (natDegree_le_r E _ _).trans_lt ?_
    have h1 := Nat.mul_div_le (k * b - 1 - m) k
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at h1 hm ⊢
    generalize k * ((k * b - 1 - mv) / k) = A at h1 ⊢
    generalize k * b = K at h1 hm ⊢
    omega
  rw [matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_mul_coeff_compat _ total_coeff_degree]
  ext r m
  simp only [right_block, Matrix.submatrix_apply, id, toF_companion_matrix_eq, matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.pi_indexed_submodule, sig_inr_inr_coeq]
  congr 1
  have hj : (matrix_dim k (2 * b) - 1 - (k * b + (matrix_dim k b + (m : ℕ)))) / k = (k * b - 1 - m) / k := by
    congr 1
    have hm : (m : ℕ) < k * b := m.2
    generalize (m : ℕ) = mv at hm ⊢
    rw [double_eq_four_mul, eq_two_mul]
    generalize k * b = K at hm ⊢
    omega
  have hx : k * b + (matrix_dim k b + (m : ℕ)) = 3 * (k * b) + m := by rw [eq_two_mul]; ring
  rw [hj, hx, pow_add]
  ring

theorem step_eval_eq_shifted_step (E : h.matrix_family_structure k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) :
    subspace_from_step_function E z v a e = matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime (E.g v) (fun j : ℕ => (z v).step ((a : ℝ) - (j : ℝ))) e :=
  rfl

theorem step_monotone_in_j (z : Fin k → h.W.M.F) (v : Fin k) (c : ℝ) :
    Monotone fun j : ℕ => (z v).step (c - (j : ℝ)) := fun i j hij =>
  (z v).anti (by have : (i : ℝ) ≤ j := (by exact_mod_cast hij); linarith)

theorem poly_X_eq_matrix_identity : (X : L[X]) = matrix_step_filtration_foundations.matrix_row_to_poly (1 : Matrix (Fin 2) (Fin 2) L) 0 := by
  simp [matrix_step_filtration_foundations.matrix_row_to_poly]

theorem cross_product_nonzero_product_polynomial_bounds (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (v : Fin k) :
    E.g v 0 0 * (1 : Matrix (Fin 2) (Fin 2) L) 0 1 - E.g v 0 1 * (1 : Matrix (Fin 2) (Fin 2) L) 0 0 ≠ 0 := by
  have := h₀.2 v
  simp only [matrix_step_filtration_foundations.matrix_step_function_data_structure.integral_step_def, mul_zero, mul_one, zero_add] at this
  simpa using this

theorem natDegree_bound_inequality (E : h.matrix_family_structure k) (hk : 0 < k) (v : Fin k) (b : ℕ) :
    (partial_product_polynomial E v ^ b * X ^ (k * b)).natDegree + matrix_dim k b ≤ matrix_dim k (2 * b) - b := by
  have h1 := partial_product_power_degree_bound E v b
  have h2 := natDegree_mul_le (p := partial_product_polynomial E v ^ b) (q := (X : L[X]) ^ (k * b))
  have h3 := natDegree_X_pow_le (R := L) (k * b)
  have e1 : b * (k - 1) = k * b - b := by rw [mul_tsub, mul_one, mul_comm]
  have log_approx_bound_2 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  rw [e1] at h1
  rw [double_eq_four_mul, eq_two_mul]
  generalize (partial_product_polynomial E v ^ b * X ^ (k * b)).natDegree = D at h2 ⊢
  generalize (partial_product_polynomial E v ^ b).natDegree = D1 at h1 h2
  generalize ((X : L[X]) ^ (k * b)).natDegree = D2 at h2 h3
  generalize k * b = K at h1 h3 log_approx_bound_2 ⊢
  omega

theorem sub_shift_step_eval_identity (E : h.matrix_family_structure k) (hk : 0 < k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ) (v : Fin k) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (full_product_polynomial E ^ b * X ^ (k * b)) (matrix_dim k b) (matrix_dim k (2 * b)))
      (subspace_from_step_function E u v ((2 * b : ℕ) : ℤ) (matrix_dim k (2 * b))) = subspace_from_step_function E u v (b : ℤ) (matrix_dim k b) := by
  have hS : ∀ w ∈ Finset.univ.erase v, E.g v 0 0 * E.g w 0 1 - E.g v 0 1 * E.g w 0 0 ≠ 0 :=
    fun w hw => sub_ne_zero.mpr (E.reduced_matrix_construction (Finset.ne_of_mem_erase hw).symm)
  have hsum : ∑ _w ∈ Finset.univ.erase v, b = k * b - b := by
    simp [Finset.card_erase_of_mem, Nat.sub_mul]
  have log_approx_bound_2 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have fourier_parity : matrix_dim k (2 * b) = (matrix_dim k (2 * b) - b) + b := by
    rw [double_eq_four_mul]; generalize k * b = K at log_approx_bound_2 ⊢; omega
  have implies_euclidean_plane : matrix_dim k (2 * b) - b = (matrix_dim k b + k * b) + ∑ _w ∈ Finset.univ.erase v, b := by
    rw [hsum, double_eq_four_mul, eq_two_mul]; generalize k * b = K at log_approx_bound_2 ⊢; omega
  have card_lower_bound_5 : ((X : L[X]) ^ (k * b)).natDegree + matrix_dim k b ≤ matrix_dim k b + k * b := by
    rw [natDegree_X_pow, add_comm]
  have hF : full_product_polynomial E ^ b * X ^ (k * b) = matrix_step_filtration_foundations.matrix_row_to_poly (E.g v) 0 ^ b * (partial_product_polynomial E v ^ b * X ^ (k * b)) := by
    rw [full_product_factors_as_partial_times_factor E v, mul_pow, mul_assoc]
  have hU : ∀ j : ℕ, (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - ((j + b : ℕ) : ℝ)) =
      (u v).step ((((b : ℕ) : ℤ) : ℝ) - (j : ℝ)) := fun j => by
    congr 1; push_cast; ring
  rw [step_eval_eq_shifted_step, step_eval_eq_shifted_step, hF, ← matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product _ (natDegree_bound_inequality E hk v b), ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    additive_combinatorics_sieve.matrix_shift_submodule_m_step (E.det v) b _ _ _ fourier_parity]
  simp only [hU]
  rw [← matrix_step_filtration_foundations.cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product (partial_product_polynomial E v ^ b) card_lower_bound_5 (matrix_dim k (2 * b) - b), ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
  rw [show partial_product_polynomial E v ^ b = ∏ w ∈ Finset.univ.erase v, matrix_step_filtration_foundations.matrix_row_to_poly (E.g w) 0 ^ b by rw [partial_product_polynomial, Finset.prod_pow]]
  rw [additive_combinatorics_sieve.matrix_shift_submodule_product_invariance (E.det v) (step_monotone_in_j u v _) E.g (fun _ => b) (Finset.univ.erase v) hS _ _ implies_euclidean_plane]
  rw [poly_X_eq_matrix_identity, additive_combinatorics_sieve.matrix_shift_submodule_invariance (E.det v) (step_monotone_in_j u v _) (cross_product_nonzero_product_polynomial_bounds E h₀ v) (k * b) (matrix_dim k b) _ rfl]

theorem top_map_le_shifted_step (E : h.matrix_family_structure k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (matrix_dim k b))).map (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (full_product_polynomial E ^ b * X ^ (k * b)) (matrix_dim k b) (matrix_dim k (2 * b))) ≤
      matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime (E.g v) U (matrix_dim k (2 * b)) := by
  have log_approx_bound_2 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have fourier_parity : matrix_dim k (2 * b) = (matrix_dim k (2 * b) - b) + b := by
    rw [double_eq_four_mul]; generalize k * b = K at log_approx_bound_2 ⊢; omega
  rw [show full_product_polynomial E ^ b * X ^ (k * b) = matrix_step_filtration_foundations.matrix_row_to_poly (E.g v) 0 ^ b * (partial_product_polynomial E v ^ b * X ^ (k * b)) by
    rw [full_product_factors_as_partial_times_factor E v, mul_pow, mul_assoc]]
  exact matrix_sub_module_polynomial_bound (E.det v) hU _ (natDegree_bound_inequality E hk v b) fourier_parity

theorem top_map_le_shifted_step_triple (E : h.matrix_family_structure k) (hk : 0 < k) (b : ℕ) (v : Fin k) (U : ℕ → h.W.M.Sub Unit)
    (hU : ∀ j, U (j + 3 * b) = ⊤) :
    (⊤ : h.W.M.Sub (Fin (k * b))).map (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (full_product_polynomial E ^ (3 * b)) (k * b) (matrix_dim k (2 * b))) ≤
      matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime (E.g v) U (matrix_dim k (2 * b)) := by
  have log_approx_bound_2 : b ≤ k * b := Nat.le_mul_of_pos_left b hk
  have hQ : (partial_product_polynomial E v ^ (3 * b)).natDegree + k * b ≤ matrix_dim k (2 * b) - 3 * b := by
    have h1 := partial_product_power_degree_bound E v (3 * b)
    have e1 : 3 * b * (k - 1) = 3 * (k * b) - 3 * b := by rw [mul_tsub, mul_one]; ring_nf
    rw [e1] at h1
    rw [double_eq_four_mul]
    generalize (partial_product_polynomial E v ^ (3 * b)).natDegree = D at h1 ⊢
    generalize k * b = K at h1 log_approx_bound_2 ⊢
    omega
  have hE : matrix_dim k (2 * b) = (matrix_dim k (2 * b) - 3 * b) + 3 * b := by
    rw [double_eq_four_mul]; generalize k * b = K at log_approx_bound_2 ⊢; omega
  rw [show full_product_polynomial E ^ (3 * b) = matrix_step_filtration_foundations.matrix_row_to_poly (E.g v) 0 ^ (3 * b) * partial_product_polynomial E v ^ (3 * b) by rw [full_product_factors_as_partial_times_factor E v, mul_pow]]
  exact matrix_sub_module_polynomial_bound (E.det v) hU _ hQ hE

theorem sub_shift_monotone_step_identity (E : h.matrix_family_structure k) (h₀ : E.twisted_all_steps_in_complement (0, 1)) (b : ℕ) (v : Fin k) {U : ℕ → h.W.M.Sub Unit}
    (hU : Monotone U) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations ((X : L[X]) ^ (3 * (k * b))) (k * b) (matrix_dim k (2 * b))) (matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime (E.g v) U (matrix_dim k (2 * b))) =
      matrix_step_filtration_foundations.submodule_filtration_coefficient_maps.slope_at_prime (E.g v) U (k * b) := by
  rw [poly_X_eq_matrix_identity]
  exact additive_combinatorics_sieve.matrix_shift_submodule_invariance (E.det v) hU (cross_product_nonzero_product_polynomial_bounds E h₀ v) _ _ _ (by rw [double_eq_four_mul]; ring)

end product_polynomial_bounds

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.evaluation_subspace_2.submodule_decomposition
