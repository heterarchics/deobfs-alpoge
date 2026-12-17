module
public import Proofs.submodule_pow_filtration

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.admissible_lattice_structure_entropy_decomposition_determinant_3.matroid_isomorphism
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub coeff_ratio_eq
universe u
variable {R : Type} [CommRing R] {N N' : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R} (e : N.matroid_isomorphism N') {ι κ : Type} [Fintype ι] [Fintype κ]

def relation_structure (A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (A' : N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem equiv_maps_normalized_element (φ : ℝ) : e.relation_structure (N.shifted_tail φ ι) (N'.shifted_tail φ ι) :=
  ⟨mem_L φ, congrArg Subtype.val ((e.shift (-φ) ι _).trans (congrArg _ (e.o ι)))⟩

theorem corresponds_pow : e.relation_structure (N.o.pow ι) (N'.o.pow ι) := ⟨N.o_in_C_unit ι, congrArg Subtype.val (e.o ι)⟩

namespace relation_structure
variable {e} {A B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {A' B' : N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {C : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} {C' : N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ}

theorem lift_zero_mem (h : e.relation_structure A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι _).2
theorem lift_ae_eq_implies_eq (h : e.relation_structure A A') (h' : e.relation_structure A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.relation_structure A A') (hB : e.relation_structure B B') : N'.rel A' B' = N.rel A B := by
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ := And.intro hA hB
  exact e.rel ι _ _
theorem atom_2 (hA : e.relation_structure A A') : N'.atom_2 A' = N.atom_2 A := by
  simp only [admissible_lattice_structure_entropy_decomposition_determinant_3.atom_2, hA.rel (corresponds_pow e), (corresponds_pow e).rel hA]
theorem mono (hA : e.relation_structure A A') (hB : e.relation_structure B B') (h : A ≤ B) : A' ≤ B' := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact (e.e ι).monotone (show (⟨A, ha⟩ : N.L ι) ≤ ⟨B, hb⟩ from h)
theorem height_sup_le_bounded_arithmetic_instances_3 (hA : e.relation_structure A A') (hB : e.relation_structure B B') : e.relation_structure (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact ⟨(N.L ι).sup_mem ha hb, congrArg Subtype.val ((e.e ι).map_sup ⟨A, ha⟩ ⟨B, hb⟩)⟩
theorem inf_map_2 (t : Matrix κ ι R) (hA : e.relation_structure A A') (hC : e.relation_structure C C') :
    e.relation_structure (A ⊓ C.preimage_2 t) (A' ⊓ C'.preimage_2 t) := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.inf_map_2 t ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem sum_submodule (hA : e.relation_structure A A') (hC : e.relation_structure C C') : e.relation_structure (A.sum_submodule C) (A'.sum_submodule C') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.sum_submodule ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem map {t : Matrix κ ι R} (ht : surjective_pair_condition t) (hA : e.relation_structure A A') : e.relation_structure (A.map t) (A'.map t) := by
  classical
  obtain ⟨⟨ha, rfl⟩, ⟨s, hs⟩⟩ := And.intro hA (right_invertible_iff_exists_right_inverse_filtration_submodule_transfer.1 ht)
  exact ⟨_, e.map t ⟨A, ha⟩ ((N.map_mem' t s hs).1 A ha) ht⟩

theorem l_modular_identity (t : Matrix κ ι R) (hA : e.relation_structure A A') (hC : e.relation_structure C C') :
    e.relation_structure (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  have key : ∀ {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} (X : M.Sub ι) (Y : M.Sub κ),
      (X.sum_submodule Y).map (Matrix.fromCols t 1) = X.map t ⊔ Y := fun X Y => by
    rw [coproduct_map_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, Matrix.fromCols_mul_fromRows,
      Matrix.fromCols_mul_fromRows]
    simp
  simpa only [key] using map (is_unit_from_cols_identity t) (sum_submodule hA hC)

theorem equiv_preserves_matrix_sup_join (v : Matrix ι κ R) {U : κ → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} {U' : κ → N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}
    (hU : ∀ i, e.relation_structure (U i) (U' i)) (hA : e.relation_structure A A') : e.relation_structure (matrix_image v U ⊔ A) (matrix_image v U' ⊔ A') := by
  classical
  have step : ∀ s : Finset κ, ∀ {B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {B' : N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}, e.relation_structure B B' →
      e.relation_structure (s.sup (fun i => vec_single_of_vanishing (fun j => v j i) (U i)) ⊔ B)
        (s.sup (fun i => vec_single_of_vanishing (fun j => v j i) (U' i)) ⊔ B') := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro B B' h; simpa using h
    | insert i s _ ih =>
      intro B B' h
      simp only [Finset.sup_insert, sup_assoc]
      exact l_modular_identity _ (hU i) (ih h)
  exact step Finset.univ hA

theorem shift (s : ℝ) (hA : e.relation_structure A A') :
    e.relation_structure (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.lift_zero_mem⟩).1 := by
  obtain ⟨ha, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι ⟨A, ha⟩)⟩

theorem eval {T : Type} {U : T → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} {U' : T → N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}
    (hU : ∀ a, e.relation_structure (U a) (U' a)) (x : FullRankSubmoduleExpression R T ι) : e.relation_structure (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | sum_submodule x x' ih ih' => exact ih.sum_submodule ih'
  | map t ht x ih => exact ih.map ht
  | mixed_transform t x x' ih ih' => exact ih.inf_map_2 t ih'
end relation_structure

theorem gen {T : Type} {U : T → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} {U' : T → N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}
    (hU : ∀ a, e.relation_structure (U a) (U' a)) (h : N.field_data U) : N'.field_data U' := by
  refine ⟨fun a => (hU a).lift_zero_mem, fun ι _ S hS ε hε => ?_⟩
  let A := (e.e ι).symm ⟨S, hS⟩
  have hA : e.relation_structure A.1 S := ⟨A.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S, hS⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι A.1 A.2 ε hε
  exact ⟨x, by rwa [hA.rel (relation_structure.eval hU x), (relation_structure.eval hU x).rel hA]⟩

end entropy_decomposition_determinant.admissible_lattice_structure_entropy_decomposition_determinant_3.matroid_isomorphism
