module

public import Proofs.bounded_antitone_word
public import Proofs.filtration_chain_maps
public import Proofs.trunc_coeff_matrix
public import Proofs.submodule_matrix_rank_properties
public import Proofs.resultant_ring_map
public import Proofs.coeff_vector_degree_bound
public import Proofs.basis_function_increment

@[expose] public section

noncomputable section
open Polynomial
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant matrix_step_filtration_foundations submodule_filtration_coefficient_maps

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem product_submodule_membership_additive_combinatorics_sieve {J : Type} [Fintype J] {A : J → M.Sub Unit} {y : J → M.W} :
    y ∈ (singletons_iInf A).1 ↔ ∀ j, (fun _ : Unit => y j) ∈ (A j).1 := by
  classical
  unfold singletons_iInf
  rw [cocycle_rotation_degree_bounds.mem_iinf_iff]
  refine forall_congr' fun j => ?_
  have h : multiplicative_action_instance M.W (fun (_ : Unit) (i : J) => if i = j then (1 : K) else 0) y = fun _ : Unit => y j := by
    funext u
    show ∑ i, (if i = j then (1 : K) else 0) • y i = y j
    simp
  show multiplicative_action_instance M.W _ y ∈ (A j).1 ↔ _
  rw [h]

theorem shift_submodule_succ (U : ℕ → M.Sub Unit) (e : ℕ) :
    (sigma_w_bound U (e + 1)).preimage_2 (bidiagonal_matrix (1 : K) 0 e) = sigma_w_bound (fun j => U (j + 1)) e := by
  have hX : bidiagonal_matrix (1 : K) 0 e = poly_coeff_matrix_matrix_step_filtration_foundations (X ^ 1 : K[X]) e (e + 1) := by
    rw [linear_poly_trunc_eq]; simp
  ext x
  show multiplicative_action_instance M.W (bidiagonal_matrix (1 : K) 0 e) x ∈ (sigma_w_bound U (e + 1)).1 ↔ x ∈ (sigma_w_bound (fun j => U (j + 1)) e).1
  rw [hX, cons_zero_shift_identity]
  simp only [sigma_w_bound]
  rw [product_submodule_membership_additive_combinatorics_sieve, product_submodule_membership_additive_combinatorics_sieve, Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    exact (U 0).1.zero_mem

theorem matrix_shift_submodule_succ {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (U : ℕ → M.Sub Unit) (e : ℕ) :
    (negated_fin_embedding g U (e + 1)).preimage_2 (bidiagonal_matrix (g 0 0) (g 0 1) e) = negated_fin_embedding g (fun j => U (j + 1)) e := by
  have hF : ∀ n, IsUnit (left_J_negation g n).det := fun n => (matrix_map_det_nonzero hg n).isUnit
  have key : bidiagonal_matrix (g 0 0) (g 0 1) e * left_J_negation g e = left_J_negation g (e + 1) * bidiagonal_matrix (1 : K) 0 e := by
    rw [step_transform_cocycle hg]
    have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0) / g.det = 1 := by
      rw [← Matrix.det_fin_two]; exact div_self hg
    have h2 : (g 0 0 * g 0 1 - g 0 1 * g 0 0) / g.det = 0 := by
      rw [mul_comm (g 0 0) (g 0 1), sub_self, zero_div]
    rw [h1, h2]
  have strict_fderiv_matrix_exp : (left_J_negation g (e + 1))⁻¹ * bidiagonal_matrix (g 0 0) (g 0 1) e = bidiagonal_matrix (1 : K) 0 e * (left_J_negation g e)⁻¹ := by
    calc (left_J_negation g (e + 1))⁻¹ * bidiagonal_matrix (g 0 0) (g 0 1) e
        = (left_J_negation g (e + 1))⁻¹ * (bidiagonal_matrix (g 0 0) (g 0 1) e * left_J_negation g e) * (left_J_negation g e)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hF e), Matrix.mul_one]
      _ = bidiagonal_matrix (1 : K) 0 e * (left_J_negation g e)⁻¹ := by
          rw [key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hF (e + 1)), Matrix.one_mul]
  simp only [negated_fin_embedding]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.mul_nonsing_inv _ (hF (e + 1))) (Matrix.nonsing_inv_mul _ (hF (e + 1))),
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.mul_nonsing_inv _ (hF e)) (Matrix.nonsing_inv_mul _ (hF e)),
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, strict_fderiv_matrix_exp, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, shift_submodule_succ]

theorem matrix_shift_submodule_m_step {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    ∀ (m : ℕ) (U : ℕ → M.Sub Unit) (e e'' : ℕ), e'' = e + m →
      (negated_fin_embedding g U e'').preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 0 ^ m) e e'') = negated_fin_embedding g (fun j => U (j + m)) e := by
  intro m
  induction m with
  | zero =>
    intro U e e'' h
    subst h
    rw [pow_zero]
    rw [cocycle_rotation_degree_bounds.trunc_one_diag_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
    rfl
  | succ m ih =>
    intro U e e'' h
    subst h
    have hp : (matrix_row_to_poly g 0 ^ m).natDegree + e ≤ e + m := by
      have := charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound g 0 m; omega
    rw [pow_succ', ← cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product (matrix_row_to_poly g 0) hp (e + (m + 1)), ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
    have hl : poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g 0) (e + m) (e + (m + 1)) = bidiagonal_matrix (g 0 0) (g 0 1) (e + m) :=
      (linear_poly_trunc_eq _ _ _).symm
    rw [hl]
    erw [matrix_shift_submodule_succ hg U (e + m)]
    rw [ih (fun j => U (j + 1)) e (e + m) rfl]
    congr 1

theorem matrix_shift_submodule_invariance {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (h : g 0 0 * g' 0 1 - g 0 1 * g' 0 0 ≠ 0) :
    ∀ (m e e'' : ℕ), e'' = e + m → (negated_fin_embedding g U e'').preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g' 0 ^ m) e e'') = negated_fin_embedding g U e := by
  intro m
  induction m with
  | zero =>
    intro e e'' h
    subst h
    rw [pow_zero]
    rw [cocycle_rotation_degree_bounds.trunc_one_diag_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
  | succ m ih =>
    intro e e'' h
    subst h
    have hp : (matrix_row_to_poly g' 0 ^ m).natDegree + e ≤ e + m := by
      have := charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound g' 0 m; omega
    rw [pow_succ', ← cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product (matrix_row_to_poly g' 0) hp (e + (m + 1)), ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
    have hl : poly_coeff_matrix_matrix_step_filtration_foundations (matrix_row_to_poly g' 0) (e + m) (e + (m + 1)) = bidiagonal_matrix (g' 0 0) (g' 0 1) (e + m) :=
      (linear_poly_trunc_eq _ _ _).symm
    rw [hl]
    erw [transformed_filtration_step_identity hg hU h (e + m)]
    exact ih e (e + m) rfl

theorem matrix_shift_submodule_product_invariance {k : ℕ} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {U : ℕ → M.Sub Unit}
    (hU : Monotone U) (log2_color_count : Fin k → Matrix (Fin 2) (Fin 2) K) (s : Fin k → ℕ) (S : Finset (Fin k))
    (hS : ∀ w ∈ S, g 0 0 * log2_color_count w 0 1 - g 0 1 * log2_color_count w 0 0 ≠ 0) :
    ∀ (e e'' : ℕ), e'' = e + ∑ w ∈ S, s w →
      (negated_fin_embedding g U e'').preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (∏ w ∈ S, matrix_row_to_poly (log2_color_count w) 0 ^ s w) e e'') = negated_fin_embedding g U e := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e e'' h
    simp only [Finset.sum_empty, add_zero] at h
    subst h
    rw [Finset.prod_empty, cocycle_rotation_degree_bounds.trunc_one_diag_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
  | @insert a S ha ih =>
    intro e e'' h
    rw [Finset.sum_insert ha] at h
    rw [Finset.prod_insert ha]
    have hp : (∏ w ∈ S, matrix_row_to_poly (log2_color_count w) 0 ^ s w).natDegree + e ≤ e + ∑ w ∈ S, s w := by
      have h1 := Polynomial.natDegree_prod_le S (fun w => matrix_row_to_poly (log2_color_count w) 0 ^ s w)
      have h2 : ∑ w ∈ S, (matrix_row_to_poly (log2_color_count w) 0 ^ s w).natDegree ≤ ∑ w ∈ S, s w :=
        Finset.sum_le_sum fun w _ => charpoly_coeff_vector_truncation.matrix_entry_polynomial_power_degree_bound _ 0 _
      omega
    rw [← cocycle_rotation_degree_bounds.trunc_mul_trunc_eq_trunc_product _ hp e'', ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
      matrix_shift_submodule_invariance hg hU (hS a (Finset.mem_insert_self a S)) (s a) (e + ∑ w ∈ S, s w) e''
        (by omega)]
    exact ih (fun w hw => hS w (Finset.mem_insert_of_mem hw)) e _ rfl

end additive_combinatorics_sieve
