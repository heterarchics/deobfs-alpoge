module

public import Proofs.empty_module_8

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pow_mono_sub_submodule_lattice_operations {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V :=
  fun _ hx => mem_sub_pow.2 fun i => h (mem_sub_pow.1 hx i)

theorem pow_add_sub (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).Sub_sum (pow κ U) :=
  sub_ext_iff_mem fun x => by simp only [mem_sub_pow, mem_sub_sup, Sum.forall]

theorem pow_map_inverse_matrix [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (U : M.Sub Unit) :
    (pow κ U).reindex_T t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (submodule_map_le_comap_iff.1 (sub_pow_map_le t U))
  rw [← mulVec_one_x (R := R) x, ← h, mulVec_mul_assoc]
  exact sub_pow_map_le s U ⟨_, hx, rfl⟩
end matroid_structure_entropy_decomposition_determinant_2.Sub

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

theorem rel_equiv_pow (e : ι ≃ κ) (U V : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁ : indicator_matrix_entropy_decomposition_determinant_2 R e.symm * (indicator_matrix_entropy_decomposition_determinant_2 R e.symm).transpose = 1 := indicator_matrix_injective_left_inverse e.symm.injective
  have h₂ : (indicator_matrix_entropy_decomposition_determinant_2 R e.symm).transpose * indicator_matrix_entropy_decomposition_determinant_2 R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← sub_pow_map_eq h₁ U, ← sub_pow_map_eq h₁ V, M.rel_map_map_eq_rel_of_split h₂]

theorem rel_pow_card_mul (ι : Type) [Fintype ι] (U V : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [M.rel_equiv_pow e, ih, Fintype.card_congr e]
  · rw [M.rel_eq_zero_of_le_modular_lattice_metric (submodule_eq_of_isEmpty _ _).le]; simp
  · intro α _ ih
    rw [M.rel_equiv_pow (Equiv.optionEquivSumPUnit.{0} α).symm, pow_add_sub, pow_add_sub, M.rel_prod_add, ih, sub_pow_unit_eq_id,
      sub_pow_unit_eq_id, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]

theorem rel_sup_left_simplify {A C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} (h : A ≤ C) (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.rel_sup_right, sup_right_comm, sup_eq_right.2 h, M.rel_join_left]

theorem rel_modular_inequality_submodule_relation_properties_2 (A B N : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have h₁ : M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N) + M.rel A N := by
    have := M.rel_triangle_inequality_modular_lattice_metric_3 (A ⊔ B) (A ⊔ N) N
    rwa [M.rel_sup_left_simplify le_sup_left, M.rel_sup_right] at this
  have h₂ : M.rel B (A ⊔ N) + M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.rel_inf_eq_rel B N, M.rel_add (le_sup_right : B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.rel_sup_right]
    exact add_le_add (M.rel_antimono_right _ (sup_le_sup inf_le_left inf_le_right)) (M.rel_antimono_right _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N) + M.rel A N + M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N + (M.rel B (A ⊔ N) + M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂

theorem rel_map_bound (t : Matrix κ ι R) (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) {N : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {N' : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ}
    (h : N.map t ≤ N') : M.rel (A.map t) N' + M.rel (A ⊓ reindex_T t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_inf_eq_rel A N, M.rel_decomposition_submodule_relation_properties t (inf_le_left : A ⊓ N ≤ A)]
  exact add_le_add (M.rel_antimono_right _ ((sub_map_mono t inf_le_right).trans h)) (M.rel_antimono_right _ inf_le_right)
end distance_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
