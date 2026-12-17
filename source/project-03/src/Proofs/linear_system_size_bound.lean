module
public import Proofs.scaled_height_bounds
public import Proofs.span_independent_coefficient_bound
import all Proofs.fiberwise_matrix_column_basis

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem linear_system_solution_size_bound {A : Matrix m n F} {v : m → F} {c : n → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (make_size_from_height_scaled F J).size (A k l) ≤ G^[i] b) (boolean_component_weight : ∀ k, (make_size_from_height_scaled F J).size (v k) ≤ G^[i] b)
    (hli : LinearIndependent F A.col) (h : A *ᵥ c = v) (l : n) : (make_size_from_height_scaled F J).size (c l) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := exists_nonsingular_eval_matrix A hli
  have hM : ∀ k l, (make_size_from_height_scaled F J).size ((A.submatrix I id) k l) ≤ G^[i] b := fun k l => hA (I k) l
  have combined_geometry_hyp : A.submatrix I id *ᵥ c = v ∘ I := by
    funext k
    simpa [Matrix.mulVec, dotProduct] using congr_fun h (I k)
  have h_basis_ext : (A.submatrix I id).cramer (v ∘ I) = (A.submatrix I id).det • c := by
    rw [← combined_geometry_hyp, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : c l = (A.submatrix I id).cramer (v ∘ I) l / (A.submatrix I id).det := by
    rw [h_basis_ext, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h₁ := (make_size_from_height_scaled F J).size_cramer_entry_le_iterated_bound hG hn hM (fun k => boolean_component_weight (I k)) l
  have h₂ := (make_size_from_height_scaled F J).size_matrix_det_le_iterated_bound hG hn hM
  rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
  exact hG.up ((size_div_le_add _ _).trans (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings h₁ h₂)) (by omega)

theorem linear_system_existence_of_bounded_solution {A : Matrix m n F} {v : m → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (make_size_from_height_scaled F J).size (A k l) ≤ G^[i] b) (boolean_component_weight : ∀ k, (make_size_from_height_scaled F J).size (v k) ≤ G^[i] b)
    (h : ∃ c, A *ᵥ c = v) : ∃ c : n → F, (∀ l, (make_size_from_height_scaled F J).size (c l) ≤ G^[i + 5] b) ∧ A *ᵥ c = v := by
  classical
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨t, hli, hcols⟩ := column_basis_from_matrix A
  obtain ⟨y, hy⟩ := column_span_transfer hcols hc₀
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hy' := linear_system_solution_size_bound hG ht (fun k l => hA k l) boolean_component_weight hli hy
  refine ⟨extend_finset_by_zero t y, fun l => ?_, by rw [matVec_extend_finset, hy]⟩
  by_cases hl : l ∈ t
  · simpa [extend_finset_by_zero, hl] using hy' ⟨l, hl⟩
  · simp only [extend_finset_by_zero, hl, dite_false]
    exact (make_size_from_height_scaled F J).size_zero_le_iterated_bound hG (i := i + 5) (b := b)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
