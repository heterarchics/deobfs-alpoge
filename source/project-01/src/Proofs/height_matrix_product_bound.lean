import Proofs.span_submodule_heights
import Proofs.homogeneous_poly_rep
set_option autoImplicit false

open Matrix
open Fintype (card)
namespace theta_abelian_variety_heights.P.homogeneous_polynomial_representation
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sub_2 (hk : tensor_extension_with_matrix_compatibility) {x : ι → Q} {y : κ → Q} (h : ∀ j, ∃ i, y j = x i ∨ y j = -x i) : ht y ≤ ht x :=
  (hk ι κ x y).2.2.2.2.2.1 fun j => .inr ((h j).imp fun _ e => e.elim (fun e => ⟨1, IsOfFinOrder.one, by rw [e, one_mul]⟩)
    fun e => ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [e, neg_one_mul]⟩)

theorem row_at_label (hk : tensor_extension_with_matrix_compatibility) (G : Matrix κ ι Q) {B : ℝ} (h : ∀ i, ht (one_2 (G i)) ≤ B) : ht (one_2 fun p : κ × ι => G p.1 p.2) ≤ card κ * B := by
  classical
  have : ∀ s : Finset κ, ht (one_2 fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1) ≤ s.card * B := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (sub_2 hk (x := product_powers 0 (1 : Unit → Q)) fun j => ⟨Fin.elim0, .inl (by cases j <;> simp [one_2, product_powers])⟩).trans_eq ((hk Unit Unit 1 1).2.2.2.2.1 0 |>.trans (by simp))
    | insert a s n ih =>
      refine (sub_2 hk (x := one_2 (Sum.elim (G a) fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1)) ?_).trans ((hk _ _ _ _).2.2.2.2.2.2.1.trans ?_)
      · rintro (_ | ⟨i, j⟩)
        · exact ⟨none, .inl rfl⟩
        by_cases e : i = a
        · exact ⟨some (.inl j), .inl (by simp [one_2, e])⟩
        · exact ⟨some (.inr (i, j)), .inl (by simp [one_2, e])⟩
      · rw [Finset.card_insert_of_notMem n]
        push_cast
        linarith [h a]
  simpa using this Finset.univ

end theta_abelian_variety_heights.P.homogeneous_polynomial_representation

theorem theta_abelian_variety_heights.P.truncated_expansion (joint_vanishing_ideal : theta_abelian_variety_heights.growack_function_properties) (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (lin : theta_abelian_variety_heights.matrix_extension_degree_bound) (growack_properties_imply_nullstellensatz_bound : theta_abelian_variety_heights.nullstellensatz_degree_bound_theta_abelian_variety_heights) : theta_abelian_variety_heights.matrix_relation_for_doubled_vectors :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ m => theta_abelian_variety_heights.P.homogeneous_polynomial_representation.index_type_constructor joint_vanishing_ideal hk lin growack_properties_imply_nullstellensatz_bound (fun _ _ _ _ G _ => theta_abelian_variety_heights.P.homogeneous_polynomial_representation.row_at_label hk G) m
