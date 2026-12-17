module
public import Proofs.step_infimum_distance_metric
public import Proofs.trunc_coeff_matrix
public import Proofs.binary_form_coefficients
public import Proofs.coeff_vector_degree_bound
public import Proofs.resultant_ring_map
public import Proofs.padic_relative_measure

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.matrix_step_filtration_foundations.cocycle_rotation_degree_bounds entropy_decomposition_determinant.matrix_step_filtration_foundations.submodule_filtration_coefficient_maps entropy_decomposition_determinant.matrix_step_filtration_foundations.charpoly_coeff_vector_truncation

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k : ℕ} (D : matrix_step_filtration_foundations.matrix_step_function_data_structure M k)

def poly_from_multiset (m : Multiset (Fin k)) : K[X] := (m.map fun v => matrix_row_to_poly (D.g v) 0).prod

def doubled_univ_multiset : Multiset (Fin k) := Finset.univ.val.bind fun v => Multiset.replicate (2 * D.R v) v

def submodule_from_data_additive_combinatorics_sieve (e : ℕ) (m : Multiset (Fin k)) (N : ℕ) : M.Sub (Fin N) :=
  (D.shifted_supremum_submodule e (N + Multiset.card m)).preimage_2 (poly_coeff_matrix_matrix_step_filtration_foundations (poly_from_multiset D m) N (N + Multiset.card m))

theorem poly_degree_bound_additive_combinatorics_sieve (m : Multiset (Fin k)) : (poly_from_multiset D m).natDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [poly_from_multiset]
  | cons v m ih =>
    simp only [poly_from_multiset, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons] at ih ⊢
    exact (natDegree_mul_le).trans (by have := matrix_column_poly_degree_le_one (D.g v) 0; omega)

theorem submodule_empty_multiset (e : ℕ) : submodule_from_data_additive_combinatorics_sieve D e 0 e = D.step_infimum_submodule e := by
  simp only [submodule_from_data_additive_combinatorics_sieve, poly_from_multiset, Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Nat.add_zero,
    trunc_one_diag_eq_one, D.diag_eq_gen]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection _

theorem submodule_doubled_univ {e : ℕ} (he : e ≤ 2 * D.total_rank_sum + 1) : submodule_from_data_additive_combinatorics_sieve D e (doubled_univ_multiset D) e = D.full_convolution_bound e e := by
  have hcard : Multiset.card (doubled_univ_multiset D) = 2 * D.total_rank_sum := by
    rw [doubled_univ_multiset, Multiset.card_bind, matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum, Finset.mul_sum]
    show (Finset.univ.val.map fun v => Multiset.card (Multiset.replicate (2 * D.R v) v)).sum = ∑ v, 2 * D.R v
    simp only [Multiset.card_replicate]
    rfl
  have H_product_rule : poly_from_multiset D (doubled_univ_multiset D) = D.product_degree_multiplicative := by
    simp [poly_from_multiset, doubled_univ_multiset, Multiset.map_bind, Multiset.prod_bind, matrix_step_filtration_foundations.matrix_step_function_data_structure.product_degree_multiplicative,
      Finset.prod_eq_multiset_prod]
  simp only [submodule_from_data_additive_combinatorics_sieve, H_product_rule, matrix_step_filtration_foundations.matrix_step_function_data_structure.full_convolution_bound, min_eq_left he]
  rw [hcard]

theorem vandermonde_map_bound {e e' : ℕ} (he : e ≤ e') (α β : K) :
    (D.shifted_supremum_submodule e e').map (bidiagonal_matrix α β e') ≤ D.shifted_supremum_submodule e (e' + 1) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff, matrix_step_filtration_foundations.matrix_step_function_data_structure.shifted_supremum_submodule, matrix_step_filtration_foundations.matrix_step_function_data_structure.shifted_supremum_submodule]
  refine iSup_le fun i => ?_
  have hi := i.isLt
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, linear_poly_trunc_eq,
    trunc_mul_trunc_eq_trunc_product _ (by rw [natDegree_X_pow]; omega)]
  have hsplit : (C α * X + C β) * X ^ (i : ℕ) = C α * X ^ ((i : ℕ) + 1) + C β * X ^ (i : ℕ) := by ring
  rw [hsplit, coefficient_map_additive_submodule_filtration_coefficient_maps, coefficient_map_smul, coefficient_map_smul]
  refine (padic_matrix_height_bounds.map_add_le_sup_cocycle_rotation_degree_bounds _ _ _).trans (sup_le ?_ ?_)
  · exact (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ) + 1, by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)
  · exact (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ _).trans
      (le_iSup_of_le (⟨(i : ℕ), by omega⟩ : Fin (e' + 1 - e + 1)) le_rfl)

theorem vandermonde_polynomial_exchange (F : K[X]) {N j : ℕ} (hF : F.natDegree ≤ j) (α β : K) :
    poly_coeff_matrix_matrix_step_filtration_foundations F (N + 1) (N + j + 1) * bidiagonal_matrix α β N = bidiagonal_matrix α β (N + j) * poly_coeff_matrix_matrix_step_filtration_foundations F N (N + j) := by
  have h1 := natDegree_linear_le (a := α) (b := β)
  rw [linear_poly_trunc_eq, linear_poly_trunc_eq, trunc_mul_trunc_eq_trunc_product _ (by omega), trunc_mul_trunc_eq_trunc_product _ (by omega), mul_comm F]

theorem submodule_cons_recursion (e : ℕ) (v : Fin k) (m : Multiset (Fin k)) (N : ℕ) :
    submodule_from_data_additive_combinatorics_sieve D e (v ::ₘ m) N = (submodule_from_data_additive_combinatorics_sieve D e m (N + 1)).preimage_2 (bidiagonal_matrix (D.g v 0 0) (D.g v 0 1) N) := by
  have h1 := natDegree_linear_le (a := D.g v 0 0) (b := D.g v 0 1)
  have coefficients_realizable_as_mvpolynomials : matrix_row_to_poly (D.g v) 0 * (m.map fun w => matrix_row_to_poly (D.g w) 0).prod =
      (m.map fun w => matrix_row_to_poly (D.g w) 0).prod * (C (D.g v 0 0) * X + C (D.g v 0 1)) := by
    rw [mul_comm]; rfl
  simp only [submodule_from_data_additive_combinatorics_sieve, poly_from_multiset, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, linear_poly_trunc_eq, trunc_mul_trunc_eq_trunc_product _ (by omega), coefficients_realizable_as_mvpolynomials, Multiset.card_cons,
    show N + (Multiset.card m + 1) = N + 1 + Multiset.card m by omega]

theorem submodule_map_shift_bound {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (α β : K) :
    (submodule_from_data_additive_combinatorics_sieve D e m N).map (bidiagonal_matrix α β N) ≤ submodule_from_data_additive_combinatorics_sieve D e m (N + 1) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff, submodule_from_data_additive_combinatorics_sieve, submodule_from_data_additive_combinatorics_sieve, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    vandermonde_polynomial_exchange _ (poly_degree_bound_additive_combinatorics_sieve D m), ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.1 (vandermonde_map_bound D he α β))

theorem submodule_cons_monotone {e N : ℕ} {m : Multiset (Fin k)} (he : e ≤ N + Multiset.card m) (v : Fin k) :
    submodule_from_data_additive_combinatorics_sieve D e m N ≤ submodule_from_data_additive_combinatorics_sieve D e (v ::ₘ m) N := by
  rw [submodule_cons_recursion, ← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff]
  exact submodule_map_shift_bound D he _ _

variable [Infinite K]

theorem vandermonde_map_truncation {α β : K} (h : D.twisted_all_steps_in_complement (β, -α)) {e e' : ℕ} (he : e ≤ e') :
    (D.shifted_supremum_submodule e (e' + 1)).preimage_2 (bidiagonal_matrix α β e') = D.shifted_supremum_submodule e e' := by
  have hab : (α, β) ≠ 0 := by
    rintro h0
    have hα : α = 0 := congrArg Prod.fst h0
    have hβ : β = 0 := congrArg Prod.snd h0
    exact h.1 (by simp [hα, hβ])
  have hq : C α * X + C β ≠ 0 := by
    intro h0
    apply hab
    have h1 := congrArg (fun f => f.coeff 1) h0
    have k_nonneg := congrArg (fun f => f.coeff 0) h0
    simp at h1 k_nonneg
    simp [h1, k_nonneg]
  refine le_antisymm ?_ (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.1 (vandermonde_map_bound D he α β))
  have hC : (D.shifted_supremum_submodule e (e' + 1)).preimage_2 (bidiagonal_matrix α β e') ≤ D.step_infimum_submodule e' := by
    rw [← D.distance_increment_step_pair h e']
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_mono _ (D.submodule_le_module_at_larger_level (by omega))
  have is_unit_preserved_under_ring_map : ((D.shifted_supremum_submodule e (e' + 1)).preimage_2 (bidiagonal_matrix α β e')).map (bidiagonal_matrix α β e') ≤
      (D.shifted_supremum_submodule e e').map (bidiagonal_matrix α β e') := by
    rw [← D.inf_map_diag_eq_diag hab he]
    exact le_inf (matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_preimage_map_le _ _) (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hC)
  have hinj : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := M.tomatroid_structure_entropy_decomposition_determinant_4) (bidiagonal_matrix α β e') ⊥ = ⊥ := by
    rw [linear_poly_trunc_eq]
    exact companion_matrix_kernel_trivial hq e' 1 natDegree_linear_le
  calc (D.shifted_supremum_submodule e (e' + 1)).preimage_2 (bidiagonal_matrix α β e')
      ≤ ((D.shifted_supremum_submodule e e').map (bidiagonal_matrix α β e')).preimage_2 (bidiagonal_matrix α β e') := matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff.1 is_unit_preserved_under_ring_map
    _ = D.shifted_supremum_submodule e e' := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_map_eq, hinj, sup_bot_eq]

theorem submodule_map_truncation {α β : K} (h : D.twisted_all_steps_in_complement (β, -α)) {e N : ℕ} {m : Multiset (Fin k)}
    (he : e ≤ N + Multiset.card m) :
    (submodule_from_data_additive_combinatorics_sieve D e m (N + 1)).preimage_2 (bidiagonal_matrix α β N) = submodule_from_data_additive_combinatorics_sieve D e m N := by
  rw [submodule_from_data_additive_combinatorics_sieve, submodule_from_data_additive_combinatorics_sieve, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    show N + 1 + Multiset.card m = N + Multiset.card m + 1 by omega,
    vandermonde_polynomial_exchange _ (poly_degree_bound_additive_combinatorics_sieve D m), ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, vandermonde_map_truncation D h he]

end additive_combinatorics_sieve
