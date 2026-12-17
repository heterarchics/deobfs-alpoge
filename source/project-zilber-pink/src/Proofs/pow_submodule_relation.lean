module

public import Proofs.empty_module_7

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem q_pow_monotone {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V := sub_pow_mono h

theorem pow_sum_decomp (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).sum_submodule (pow κ U) := by
  ext
  simp [mem_sub_pow, mem_sub_sup, Sum.forall]

theorem pow_map_eq_pow_of_mul_eq_one [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (U : M.Sub Unit) : (pow κ U).preimage_2 t = pow ι U := by
  refine le_antisymm ?_ (map_le_iff_le_comap_2.mp (pow_map_le_pow_interval_module_maps t U))
  rw [← sub_comap_one_eq_self_matrix_split_and_selection (pow ι U), ← h, ← sub_comap_compose]
  exact sub_comap_mono t (map_le_iff_le_comap_2.mp (pow_map_le_pow_interval_module_maps s U))
end matroid_structure_entropy_decomposition_determinant_4.Sub

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

private theorem equiv_matrix_mul_equiv_symm_eq_one [DecidableEq ι] (e : ι ≃ κ) : indicator_matrix_entropy_decomposition_determinant_3 R e * indicator_matrix_entropy_decomposition_determinant_3 R e.symm = 1 := by
  rw [indicator_matrix_mul_submatrix_entropy_decomposition_determinant_3]
  ext i j
  simp [indicator_matrix_entropy_decomposition_determinant_3, Matrix.one_apply, eq_comm]

theorem rel_pow_invariant_under_equiv (e : ι ≃ κ) (U V : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h := e.symm_symm ▸ equiv_matrix_mul_equiv_symm_eq_one (R := R) e.symm
  rw [← pow_map_eq_pow_of_right_inverse h U, ← pow_map_eq_pow_of_right_inverse h V]
  exact M.rel_map_left_inverse (equiv_matrix_mul_equiv_symm_eq_one e) _ _

private theorem rel_pow_fin_n_eq_nsmul (n : ℕ) (U V : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) :
    M.rel (pow (Fin n) U) (pow (Fin n) V) = n * M.rel U V := by
  induction n with
  | zero =>
    rw [M.rel_zero_of_le (le_iff_forall_b_le.mpr fun x _ => mem_sub_pow.mpr fun i => i.elim0)]
    simp
  | succ n ih =>
    rw [M.rel_pow_invariant_under_equiv finSumFinEquiv, pow_sum_decomp, pow_sum_decomp, M.rel_comap_additive, ih,
      ← M.rel_pow_invariant_under_equiv finOneEquiv, sub_pow_unit_eq_id, sub_pow_unit_eq_id]
    push_cast
    ring

theorem rel_pow_fintype_eq_card_nsmul (ι : Type) [Fintype ι] (U V : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  rw [← M.rel_pow_invariant_under_equiv (Fintype.equivFin ι), rel_pow_fin_n_eq_nsmul]

theorem rel_sup_of_le_right {A C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (h : A ≤ C) (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.rel_sup_right_eq_submodule_relation_properties, sup_comm A, sup_assoc, sup_eq_right.mpr h, M.rel_sup_right_eq_submodule_relation_properties]

theorem rel_sup_add_inf_le_add (A B N : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have hb : B ⊓ N ≤ B := inf_le_left
  have h₁ : M.rel (A ⊔ B) (B ⊓ N ⊔ A) = M.rel B (B ⊓ N ⊔ A) := by
    rw [← M.rel_sup_left_eq B, sup_assoc, sup_eq_right.mpr (hb.trans le_sup_right)]
  calc M.rel (A ⊔ B) N + M.rel (A ⊓ B) N
      ≤ M.rel B (B ⊓ N ⊔ A) + M.rel A N + M.rel (B ⊓ (B ⊓ N ⊔ A)) (B ⊓ N) := by
        refine add_le_add ((M.rel_triangle_ineq _ (B ⊓ N ⊔ A) N).trans_eq ?_)
          ((M.rel_mono_left_modular_lattice_metric_3 (le_inf inf_le_right (inf_le_left.trans le_sup_right)) N).trans_eq
            (M.rel_meet_congr ?_))
        · rw [h₁, M.rel_sup_of_le_right inf_le_right]
        · rw [inf_assoc, inf_inf_distrib_left]
    _ = M.rel A N + M.rel B N := by
        rw [← M.rel_inf_eq_rel B N, ← M.rel_inf_eq_rel B (B ⊓ N ⊔ A),
          M.rel_add (le_inf hb (le_sup_left : B ⊓ N ≤ B ⊓ N ⊔ A)) inf_le_left]
        ac_rfl

theorem rel_map_add_rel_inf_le_rel (t : Matrix κ ι R) (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) {N : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}
    {N' : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (h : N.map t ≤ N') :
    M.rel (A.map t) N' + M.rel (A ⊓ preimage_2 t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_inf_eq_rel A N, M.rel_decomposition_map t inf_le_left]
  exact add_le_add (M.rel_antitone_right_submodule_relation_properties _ ((sub_map_mono t inf_le_right).trans h))
    (M.rel_antitone_right_submodule_relation_properties _ inf_le_right)
end distance_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
