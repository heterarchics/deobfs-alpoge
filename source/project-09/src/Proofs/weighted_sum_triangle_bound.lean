import Proofs.system_transfer_height

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.valuation_height_bounds_2
open Finset V V.height_bound_system

namespace system_weighted_sum

theorem system_weighted_sum_identity (S : System) {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.valid_induction_hypothesis x v) (I : S.σ → S.σ ⊕ S.ν) (s : S.σ) {b : S.σ ⊕ S.ν} (hb : S.β b = S.β (.inl s)) :
    determinant_evaluation_bound.reindexed_matrix_det S v I * x b = ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      determinant_evaluation_bound.reindexed_matrix_det S v (Function.update I t b) := by
  classical
  set A : Matrix S.σ S.σ F := Matrix.of fun r t => v r (I t) with hA
  have hc : ∀ t, Matrix.cramer A (fun r => v r b) t = determinant_evaluation_bound.reindexed_matrix_det S v (Function.update I t b) := by
    intro t
    rw [Matrix.cramer_apply, determinant_evaluation_bound.reindexed_matrix_det]
    congr 1
    ext r t'
    by_cases ht : t' = t
    · subst ht
      simp
    · simp [hA, ht]
  have e := congrArg (fun y : S.σ → F =>
    ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * y r)
    (Matrix.mulVec_cramer A (fun r => v r b))
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hc] at e
  have lhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)),
      x (.inl r) * ∑ t, A r t * determinant_evaluation_bound.reindexed_matrix_det S v (Function.update I t b) =
      ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
        determinant_evaluation_bound.reindexed_matrix_det S v (Function.update I t b) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul, ← determinant_evaluation_bound.inverse_matrix_column_identity S h]
    rfl
  have rhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * (A.det * v r b) =
      determinant_evaluation_bound.reindexed_matrix_det S v I * x b := by
    simp only [mul_left_comm _ A.det, ← Finset.mul_sum, determinant_evaluation_bound.inverse_matrix_column_identity S h, hb, ite_true]
    rfl
  rw [← lhs, ← rhs]
  exact e.symm

end system_weighted_sum

theorem triangle_inequality_product_bound : system_weighted_sum := by
  classical
  intro S F _ x v h abv κ hκ I hI s b hb
  obtain ⟨t0, height_of_finite_family_nonneg, h_max_image_3⟩ := Finset.exists_max_image (univ.filter fun t => S.β (.inl t) = S.β (.inl s))
    (fun t => abv (x (I t)) * abv (determinant_evaluation_bound.reindexed_matrix_det S v (Function.update I t b))) ⟨s, by simp⟩
  refine ⟨t0, (Finset.mem_filter.mp height_of_finite_family_nonneg).2, ?_⟩
  have hsum := hκ (fun t => (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      determinant_evaluation_bound.reindexed_matrix_det S v (Function.update I t b))
    (abv (x (I t0)) * abv (determinant_evaluation_bound.reindexed_matrix_det S v (Function.update I t0 b)))
    (by positivity) (fun t => by
      split_ifs with h_index_2
      · rw [map_mul]
        exact h_max_image_3 t (by simp [← hI t, h_index_2])
      · simp only [zero_mul, map_zero]
        positivity)
  rw [← system_weighted_sum.system_weighted_sum_identity S h I s hb, map_mul] at hsum
  rw [mul_comm (abv (x b)), mul_assoc]
  exact hsum

end bounded_height_framework.decomposition_data_divisor_weight_renamings.valuation_height_bounds_2
