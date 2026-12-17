module
public import Proofs.submodule_pow_filtration

@[expose] public section

open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.admissible_lattice_structure_entropy_decomposition_determinant_3.matroid_isomorphism
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub filtration_submodule_transfer
universe u
variable {R : Type} [CommRing R] {N N' : admissible_lattice_structure_entropy_decomposition_determinant_3.{u} R} (e : N.matroid_isomorphism N') {ι κ : Type} [Fintype ι] [Fintype κ]

def submodule_correspondence (A : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (A' : N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : Prop := ∃ h : A ∈ N.L ι, (e.e ι ⟨A, h⟩).1 = A'

theorem equiv_maps_normalized_element (φ : ℝ) : e.submodule_correspondence (N.shifted_tail φ ι) (N'.shifted_tail φ ι) :=
  ⟨mem_L φ, congrArg Subtype.val ((e.shift (-φ) ι _).trans (congrArg _ (e.o ι)))⟩

theorem corresponds_pow : e.submodule_correspondence (N.o.pow ι) (N'.o.pow ι) := ⟨N.o_in_C_unit ι, congrArg Subtype.val (e.o ι)⟩

namespace submodule_correspondence
variable {e} {A B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {A' B' : N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {C : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} {C' : N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ}

theorem above_mem_C (h : e.submodule_correspondence A A') : A' ∈ N'.L ι := h.2 ▸ (e.e ι _).2
theorem unique_2 (h : e.submodule_correspondence A A') (h' : e.submodule_correspondence A B') : A' = B' := h.2.symm.trans h'.2

theorem rel (hA : e.submodule_correspondence A A') (hB : e.submodule_correspondence B B') : N'.rel A' B' = N.rel A B := by
  obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ := And.intro hA hB
  exact e.rel ι _ _
theorem lub_value (hA : e.submodule_correspondence A A') : N'.lub_value A' = N.lub_value A := by
  simp only [admissible_lattice_structure_entropy_decomposition_determinant_3.lub_value, hA.rel (corresponds_pow e), (corresponds_pow e).rel hA]
theorem mono (hA : e.submodule_correspondence A A') (hB : e.submodule_correspondence B B') (h : A ≤ B) : A' ≤ B' := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact (e.e ι).monotone (show (⟨A, ha⟩ : N.L ι) ≤ ⟨B, hb⟩ from h)
theorem sup_2 (hA : e.submodule_correspondence A A') (hB : e.submodule_correspondence B B') : e.submodule_correspondence (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩⟩ := And.intro hA hB
  exact ⟨(N.L ι).sup_mem ha hb, congrArg Subtype.val ((e.e ι).map_sup ⟨A, ha⟩ ⟨B, hb⟩)⟩
theorem inf_map_2 (t : Matrix κ ι R) (hA : e.submodule_correspondence A A') (hC : e.submodule_correspondence C C') :
    e.submodule_correspondence (A ⊓ C.preimage_2 t) (A' ⊓ C'.preimage_2 t) := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.inf_map_2 t ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem sum_submodule (hA : e.submodule_correspondence A A') (hC : e.submodule_correspondence C C') : e.submodule_correspondence (A.sum_submodule C) (A'.sum_submodule C') := by
  obtain ⟨⟨ha, rfl⟩, ⟨hc, rfl⟩⟩ := And.intro hA hC
  exact ⟨_, e.sum_submodule ⟨A, ha⟩ ⟨C, hc⟩⟩
theorem map {t : Matrix κ ι R} (ht : surjective_pair_condition t) (hA : e.submodule_correspondence A A') : e.submodule_correspondence (A.map t) (A'.map t) := by
  classical
  obtain ⟨⟨ha, rfl⟩, ⟨s, hs⟩⟩ := And.intro hA (right_invertible_iff_exists_right_inverse_filtration_submodule_transfer.1 ht)
  exact ⟨_, e.map t ⟨A, ha⟩ ((N.map_mem' t s hs).1 A ha) ht⟩

theorem l_modular_identity (t : Matrix κ ι R) (hA : e.submodule_correspondence A A') (hC : e.submodule_correspondence C C') :
    e.submodule_correspondence (A.map t ⊔ C) (A'.map t ⊔ C') := by
  classical
  have key : ∀ {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} (X : M.Sub ι) (Y : M.Sub κ),
      (X.sum_submodule Y).map (Matrix.fromCols t 1) = X.map t ⊔ Y := fun X Y => by
    rw [coproduct_map_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, Matrix.fromCols_mul_fromRows,
      Matrix.fromCols_mul_fromRows]
    simp
  simpa only [key] using map (is_unit_from_cols_identity t) (sum_submodule hA hC)

theorem equiv_preserves_matrix_sup_join (v : Matrix ι κ R) {U : κ → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} {U' : κ → N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}
    (hU : ∀ i, e.submodule_correspondence (U i) (U' i)) (hA : e.submodule_correspondence A A') : e.submodule_correspondence (matrix_image v U ⊔ A) (matrix_image v U' ⊔ A') := by
  classical
  have step : ∀ s : Finset κ, ∀ {B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} {B' : N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι}, e.submodule_correspondence B B' →
      e.submodule_correspondence (s.sup (fun i => Sub_scaled (fun j => v j i) (U i)) ⊔ B)
        (s.sup (fun i => Sub_scaled (fun j => v j i) (U' i)) ⊔ B') := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro B B' h; simpa using h
    | insert i s _ ih =>
      intro B B' h
      simp only [Finset.sup_insert, sup_assoc]
      exact l_modular_identity _ (hU i) (ih h)
  exact step Finset.univ hA

theorem shift (s : ℝ) (hA : e.submodule_correspondence A A') :
    e.submodule_correspondence (N.shift s ι ⟨A, hA.1⟩).1 (N'.shift s ι ⟨A', hA.above_mem_C⟩).1 := by
  obtain ⟨ha, rfl⟩ := hA
  exact ⟨(N.shift s ι _).2, congrArg Subtype.val (e.shift s ι ⟨A, ha⟩)⟩

theorem eval {T : Type} {U : T → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} {U' : T → N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}
    (hU : ∀ a, e.submodule_correspondence (U a) (U' a)) (x : FullRankSubmoduleExpression R T ι) : e.submodule_correspondence (x.eval U) (x.eval U') := by
  induction x with
  | gen a => exact hU a
  | sum_submodule x x' ih ih' => exact ih.sum_submodule ih'
  | map t ht x ih => exact ih.map ht
  | mixed_transform t x x' ih ih' => exact ih.inf_map_2 t ih'
end submodule_correspondence

theorem gen {T : Type} {U : T → N.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit} {U' : T → N'.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit}
    (hU : ∀ a, e.submodule_correspondence (U a) (U' a)) (h : N.span_relation_cone_pairing_decomposition U) : N'.span_relation_cone_pairing_decomposition U' := by
  refine ⟨fun a => (hU a).above_mem_C, fun ι _ S hS ε hε => ?_⟩
  let A := (e.e ι).symm ⟨S, hS⟩
  have hA : e.submodule_correspondence A.1 S := ⟨A.2, congrArg Subtype.val ((e.e ι).apply_symm_apply ⟨S, hS⟩)⟩
  obtain ⟨x, hx⟩ := h.2 ι A.1 A.2 ε hε
  exact ⟨x, by rwa [hA.rel (submodule_correspondence.eval hU x), (submodule_correspondence.eval hU x).rel hA]⟩

end entropy_decomposition_determinant.admissible_lattice_structure_entropy_decomposition_determinant_3.matroid_isomorphism
