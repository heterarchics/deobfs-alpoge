module

public import Proofs.filtration_submodule_transfer

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.norm_structure_entropy_decomposition_determinant.structure_sigma_decomposition_and_lattice
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub filtration_submodule_transfer
universe u
variable {R : Type} [CommRing R] {N N' : norm_structure_entropy_decomposition_determinant.{u} R} (e : N.structure_sigma_decomposition_and_lattice N') {ι κ : Type} [Fintype ι] [Fintype κ]

def relation_structure (A : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (A' : N'.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem corresponds_of_param (φ : ℝ) : e.relation_structure (N.shifted_tail φ ι) (N'.shifted_tail φ ι) :=
  ⟨mem_L φ, congrArg Subtype.val ((e.shift (-φ) ι ⟨_, N.T_o_in_C_unit ι⟩).trans (by rw [e.o]))⟩

theorem corresponds_pow : e.relation_structure (N.o.pow ι) (N'.o.pow ι) := ⟨N.T_o_in_C_unit ι, congrArg Subtype.val (e.o ι)⟩

namespace relation_structure
variable {e} {A B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {A' B' : N'.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι} {C : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} {C' : N'.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ}

theorem mem_2 (h : e.relation_structure A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι ⟨A, h.1⟩).2

theorem unique_2 (h : e.relation_structure A A') (h' : e.relation_structure A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.relation_structure A A') (hB : e.relation_structure B B') : N'.rel A' B' = N.rel A B := by
  rw [← hA.2, ← hB.2, e.rel]

theorem atom_2 (hA : e.relation_structure A A') : N'.atom_2 A' = N.atom_2 A := by
  rw [norm_structure_entropy_decomposition_determinant.atom_2, norm_structure_entropy_decomposition_determinant.atom_2, hA.rel e.corresponds_pow, e.corresponds_pow.rel hA]

theorem mono (hA : e.relation_structure A A') (hB : e.relation_structure B B') (h : A ≤ B) : A' ≤ B' :=
  N'.strict ((hA.rel hB).trans (N.rel_eq_zero_of_le_modular_lattice_metric h))

theorem sup_2 (hA : e.relation_structure A A') (hB : e.relation_structure B B') : e.relation_structure (A ⊔ B) (A' ⊔ B') :=
  ⟨(N.L ι).supClosed hA.1 hB.1, by
    rw [← hA.2, ← hB.2]
    exact congrArg Subtype.val ((e.e ι).map_sup ⟨A, hA.1⟩ ⟨B, hB.1⟩)⟩

theorem inf_map_2 (t : Matrix κ ι R) (hA : e.relation_structure A A') (hC : e.relation_structure C C') :
    e.relation_structure (A ⊓ C.reindex_T t) (A' ⊓ C'.reindex_T t) :=
  ⟨N.inf_image_preserves_Q t _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.inf_map_2 t ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem Sub_sum (hA : e.relation_structure A A') (hC : e.relation_structure C C') : e.relation_structure (A.Sub_sum C) (A'.Sub_sum C') :=
  ⟨N.sum_submodule_mem _ hA.1 _ hC.1, by rw [← hA.2, ← hC.2]; exact e.Sub_sum ⟨A, hA.1⟩ ⟨C, hC.1⟩⟩

theorem map {t : Matrix κ ι R} (ht : surjective_pair_condition t) (hA : e.relation_structure A A') : e.relation_structure (A.map t) (A'.map t) := by
  classical
  obtain ⟨s, hs⟩ := iff_right_inverse.1 ht
  have h := (N.map_mem' t s hs).1 A hA.1
  exact ⟨h, by rw [← hA.2]; exact e.map t ⟨A, hA.1⟩ h ht⟩

theorem map_sup_2 (t : Matrix κ ι R) (hA : e.relation_structure A A') (hC : e.relation_structure C C') :
    e.relation_structure (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  simpa only [sub_map_fromCols, Sub.sub_map_one] using (hA.Sub_sum hC).map (is_unit_from_cols_identity t)

theorem span_sup_x (v : Matrix ι κ R) {U : κ → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} {U' : κ → N'.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit}
    (hU : ∀ i, e.relation_structure (U i) (U' i)) (hA : e.relation_structure A A') : e.relation_structure (matrix_image v U ⊔ A) (matrix_image v U' ⊔ A') := by
  classical
  unfold matrix_image
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, bot_sup_eq] using hA
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_assoc, sup_assoc]
    exact (hU i).map_sup_2 _ ih

theorem shift (s : ℝ) (hA : e.relation_structure A A') :
    e.relation_structure (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.mem_2⟩).1 := by
  obtain ⟨h, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι _)⟩

theorem eval {T : Type} {U : T → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} {U' : T → N'.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hU : ∀ a, e.relation_structure (U a) (U' a))
    (x : FullRankSubmoduleExpression R T ι) : e.relation_structure (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | Sub_sum _ _ h h' => exact h.Sub_sum h'
  | map _ ht _ h => exact h.map ht
  | mixed_transform t _ _ h h' => exact h.inf_map_2 t h'
end relation_structure

theorem gen {T : Type} {U : T → N.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} {U' : T → N'.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit} (hU : ∀ a, e.relation_structure (U a) (U' a))
    (h : N.field_data U) : N'.field_data U' := by
  refine ⟨fun a => (hU a).mem_2, fun ι _ S' hS' ε hε => ?_⟩
  let S := (e.e ι).symm ⟨S', hS'⟩
  have hS : e.relation_structure S.1 S' := ⟨S.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S', hS'⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι S.1 S.2 ε hε
  exact ⟨x, by rwa [hS.rel (relation_structure.eval hU x), (relation_structure.eval hU x).rel hS]⟩

end entropy_decomposition_determinant.norm_structure_entropy_decomposition_determinant.structure_sigma_decomposition_and_lattice
