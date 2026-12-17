module
public import Proofs.resultant_ring_map
public import Proofs.pi_map_submodule_rank
import Proofs.linear_factor_splits
import Proofs.lower_triangular_identity

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace step_data_invariance_submodule
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def submodule_map_by_matrix (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (singletons_iInf fun j : Fin e => X j).map (matrix_from_poly_coeffs g e)

theorem submodule_map_inverse_relation (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrix_from_poly_coeffs g e) = A.preimage_2 (matrix_from_poly_coeffs g⁻¹ e) := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 ?_ ?_ A <;> simp [← mul_anti, hg, matrix_fn_identity]

theorem top_when_full (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : submodule_map_by_matrix g X e = ⊤ := by
  simp only [submodule_map_by_matrix, hX, pi_map_top, submodule_map_inverse_relation hg, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_top]

private theorem upper_triangular_entry_zero {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    matrix_from_poly_coeffs u e i j = 0 := by
  show (matrix_row_to_poly u 0 ^ (j : ℕ) * matrix_row_to_poly u 1 ^ (e - 1 - j)).coeff i = 0
  refine Polynomial.X_pow_dvd_iff.1 (dvd_mul_of_dvd_left ?_ _) i h
  simp [matrix_row_to_poly, hu, mul_pow]

private theorem inequality_scaled_rows (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    submodule_map_by_matrix g' X e ≤ submodule_map_by_matrix g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have height_zero_one_bound_2 : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.mul_apply]
    simp_rw [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hu]
    simp
  rw [submodule_map_by_matrix, submodule_map_by_matrix, ← Matrix.nonsing_inv_mul_cancel_right g g' hu, mul_anti, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (lower_triangular_map_le_identity_matrix_step_filtration_foundations_3 (fun a b hab => hX hab) fun i j hij => upper_triangular_entry_zero height_zero_one_bound_2 hij)

theorem equality_scaled_rows (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    submodule_map_by_matrix g' X e = submodule_map_by_matrix g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun k => by simp [h])
  refine le_antisymm (inequality_scaled_rows hg h hX e) (inequality_scaled_rows hg' (c := c⁻¹) ?_ hX e)
  rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem cons_identity {e : ℕ} (y : Fin e → M.W) : base_tag_true M.W (bidiagonal_matrix (1 : K) 0 e) y = Fin.cons 0 y := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [mulVec_apply_x, bidiagonal_matrix, Fin.val_inj]
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp_all

private theorem snoc_identity {e : ℕ} (y : Fin e → M.W) : base_tag_true M.W (bidiagonal_matrix (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;>
    simp [mulVec_apply_x, bidiagonal_matrix, Fin.val_inj, fun i : Fin e => i.isLt.ne']

private theorem shift_map_identity (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (singletons_iInf fun j : Fin (e + 1) => X' j) = (singletons_iInf fun j : Fin e => X j).map (bidiagonal_matrix 1 0 e) := by
  ext x
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, pi_mem_iff_forall]
  simp_rw [cons_identity]
  constructor
  · intro hx
    have h0 : x 0 = 0 := congrFun (by simpa [h₀] using hx 0) ()
    refine ⟨Fin.tail x, (pi_mem_iff_forall _ _).2 fun j => by simpa [h, Fin.tail] using hx j.succ, ?_⟩
    rw [← h0, Fin.cons_self_tail]
  · rintro ⟨y, hy, rfl⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [h₀]
      rfl
    · simpa [h] using (pi_mem_iff_forall _ _).1 hy j

private theorem sub_shift_truncation_identity (X : ℕ → M.Sub Unit) (e : ℕ) :
    (singletons_iInf fun j : Fin (e + 1) => X j).preimage_2 (bidiagonal_matrix 0 1 e) = singletons_iInf fun j : Fin e => X j := by
  ext y
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, snoc_identity, pi_mem_iff_forall, pi_mem_iff_forall, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, and_iff_left_iff_imp]
  exact fun _ => (X e).1.zero_mem

theorem shifted_sequence_map_decomposition (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    submodule_map_by_matrix g X' (e + 1) = (submodule_map_by_matrix g X e).map (bidiagonal_matrix (g 0 0) (g 0 1) e) := by
  simp [submodule_map_by_matrix, shift_map_identity h₀ h, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, linear_product_factorization_valuations.matrix_recurrence_identity_linear_product_factorization_valuations_3]

private theorem nonsingular_truncation_identity (hg : g.det ≠ 0) (e : ℕ) :
    (submodule_map_by_matrix g X (e + 1)).preimage_2 (bidiagonal_matrix (g 1 0) (g 1 1) e) = submodule_map_by_matrix g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have hm : matrix_from_poly_coeffs g⁻¹ (e + 1) * bidiagonal_matrix (g 1 0) (g 1 1) e = bidiagonal_matrix (0 : K) 1 e * matrix_from_poly_coeffs g⁻¹ e := by
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv g hu) 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp [linear_product_factorization_valuations.matrix_recurrence_identity_linear_product_factorization_valuations_3, h1]
  rw [submodule_map_by_matrix, submodule_map_by_matrix, submodule_map_inverse_relation hg, submodule_map_inverse_relation hg, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, hm, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, sub_shift_truncation_identity]

theorem monotone_truncation_identity (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (submodule_map_by_matrix g X (e + 1)).preimage_2 (bidiagonal_matrix α β e) = submodule_map_by_matrix g X e := by
  have hg₁ : (!![g 0 0, g 0 1; α, β]).det ≠ 0 := by rw [Matrix.det_fin_two_of]; exact sub_ne_zero.2 h
  have height_bound_bilinear : (!![g 0 0, g 0 1; α, β]) 0 = (1 : K) • g 0 := by ext k; fin_cases k <;> simp
  simpa [equality_scaled_rows hg hg₁ height_bound_bilinear hX] using nonsingular_truncation_identity (X := X) hg₁ e

end step_data_invariance_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
