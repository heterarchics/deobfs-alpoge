module

public import Proofs.matrix_ring_homomorphism
public import Proofs.pi_submodule_lattice
import Proofs.linear_factor_decomposition
import Proofs.triangular_map_identity

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace step_data_invariance_submodule
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def submodule_map_by_matrix (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (singletons_iInf fun j : Fin e => X j).map (matrix_to_companion_matrix g e)

theorem map_inverse_relation (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (matrix_to_companion_matrix g e) = A.reindex_T (matrix_to_companion_matrix g⁻¹ e) :=
  sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (by rw [← charpoly_mul_reversal, Matrix.nonsing_inv_mul g hg.isUnit, charpoly_one_x])
    (by rw [← charpoly_mul_reversal, Matrix.mul_nonsing_inv g hg.isUnit, charpoly_one_x]) A

theorem full_submodule_preservation (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : submodule_map_by_matrix g X e = ⊤ := by
  simp only [submodule_map_by_matrix, hX, pi_submodule_top_eq_top, map_inverse_relation hg, sub_comap_top]

private theorem binomial_vanishing {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    matrix_to_companion_matrix u e i j = 0 := by
  rw [matrix_to_companion_matrix, matrix_row_to_poly, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i : ℕ) < j from h)), mul_zero]

private theorem submodule_inequality_proportional (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    submodule_map_by_matrix g' X e ≤ submodule_map_by_matrix g X e := by
  have eq : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [submodule_map_by_matrix, eq, charpoly_mul_reversal, ← Sub.map_map_composition_hahn_series_coefficients_and_embeddings]
  exact Sub.sub_map_mono _ (lower_triangular_map_le_identity_matrix_step_filtration_foundations_2 (fun _ _ hij => hX hij) fun _ _ => binomial_vanishing hu)

theorem submodule_equality_proportional (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    submodule_map_by_matrix g' X e = submodule_map_by_matrix g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (submodule_inequality_proportional hg h hX e) (submodule_inequality_proportional hg' (c := c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)

private theorem cons_embedding_identity {e : ℕ} (y : Fin e → M.W) : base_tag_true M.W (bidiagonal_matrix (1 : K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [mulVec_apply_x, bidiagonal_matrix, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]

private theorem snoc_embedding_identity {e : ℕ} (y : Fin e → M.W) : base_tag_true M.W (bidiagonal_matrix (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [mulVec_apply_x, bidiagonal_matrix, fun j : Fin e => j.2.ne']
  · simp [mulVec_apply_x, bidiagonal_matrix, Fin.val_inj]

private theorem shifted_family_map_decomposition (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (singletons_iInf fun j : Fin (e + 1) => X' j) = (singletons_iInf fun j : Fin e => X j).map (bidiagonal_matrix 1 0 e) := by
  refine Sub.ext fun x => (pi_sub_mem_iff _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.mem_sub_map, pi_sub_mem_iff, cons_embedding_identity, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have : x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩

private theorem pullback_shift_identity (X : ℕ → M.Sub Unit) (e : ℕ) :
    (singletons_iInf fun j : Fin (e + 1) => X j).reindex_T (bidiagonal_matrix 0 1 e) = singletons_iInf fun j : Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.mem_sub_comap, pi_sub_mem_iff, snoc_embedding_identity, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)

theorem submodule_map_recursion (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    submodule_map_by_matrix g X' (e + 1) = (submodule_map_by_matrix g X e).map (bidiagonal_matrix (g 0 0) (g 0 1) e) := by
  rw [submodule_map_by_matrix, submodule_map_by_matrix, shifted_family_map_decomposition h₀ h, Sub.map_map_composition_hahn_series_coefficients_and_embeddings, Sub.map_map_composition_hahn_series_coefficients_and_embeddings, linear_product_factorization_valuations.unit_succ_mul_triv_eq_triv_mul_unit]
  simp

private theorem submodule_pullback_recursion (hg : g.det ≠ 0) (e : ℕ) :
    (submodule_map_by_matrix g X (e + 1)).reindex_T (bidiagonal_matrix (g 1 0) (g 1 1) e) = submodule_map_by_matrix g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [submodule_map_by_matrix, submodule_map_by_matrix, map_inverse_relation hg, map_inverse_relation hg, sub_comap_comap, linear_product_factorization_valuations.unit_succ_mul_triv_eq_triv_mul_unit, inv, inv,
    ← sub_comap_comap, ← pullback_shift_identity X e]
  simp

theorem general_pullback_invariance (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (submodule_map_by_matrix g X (e + 1)).reindex_T (bidiagonal_matrix α β e) = submodule_map_by_matrix g X e := by
  have det : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row : (!![g 0 0, g 0 1; α, β] : Matrix (Fin 2) (Fin 2) K) 0 = (1 : K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← submodule_equality_proportional hg det row hX, ← submodule_equality_proportional hg det row hX]
  exact submodule_pullback_recursion det e

end step_data_invariance_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
