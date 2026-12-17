module

public import Proofs.distance_structure_axioms
public import Proofs.submodule_decomposition_factorization
public import Proofs.ordered_module_surjection
import Proofs.ultrafilter_limit_subobjects

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_triangle_ineq (A B C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  exact ultrafilter_limit_completeness.rel_triangle_ineq M A B C
theorem rel_meet_contract (A B C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  exact ultrafilter_limit_completeness.rel_meet_contract M A B C
theorem rel_join_contract (A B C : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  exact ultrafilter_limit_completeness.rel_join_contract M A B C
theorem rel_monotone_map_le (t : Matrix κ ι R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  exact ultrafilter_limit_completeness.rel_monotone_map_le M t A B
theorem rel_monotone_under_map (t : Matrix κ ι R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (A.preimage_2 t) (B.preimage_2 t) ≤ M.rel A B := by
  exact ultrafilter_limit_completeness.rel_monotone_under_map M t A B
end distance_structure_entropy_decomposition_determinant
namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R]
theorem exists_faithful_embedding (M : distance_structure_entropy_decomposition_determinant.{u} R) (h : M.distance_completeness) : ∃ (N : strict_complete_distance.{u} R) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  exact ultrafilter_limit_completeness.exists_faithful_embedding M h
def _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Hom.nonvanishing_existence {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {N : distance_structure_entropy_decomposition_determinant.{u} R} (φ : M.Hom N.tomatroid_structure_entropy_decomposition_determinant_4) : Prop :=
  ∀ ι [Fintype ι] (B : N.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem distance_completeness.existence_of_phi_good_function_structure {M : distance_structure_entropy_decomposition_determinant.{u} R} (h : M.distance_completeness) {ι : Type} [Fintype ι]
    (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := ultrafilter_limit_completeness.existence_of_phi_good_function_structure h (ultrafilter_limit_completeness.cauchy_seq_iff_edist_small.2 hA)
  exact ⟨B, ultrafilter_limit_completeness.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3.1 hB⟩
theorem cauchy_implies_property {M : distance_structure_entropy_decomposition_determinant.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.distance_completeness := by
  refine ultrafilter_limit_completeness.cauchy_implies_property fun ι _ A hA => ?_
  obtain ⟨B, hB⟩ := h ι A (ultrafilter_limit_completeness.cauchy_seq_iff_edist_small.1 hA)
  exact ⟨B, ultrafilter_limit_completeness.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3.2 hB⟩
theorem _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Hom.nonvanishing_existence.extend_2 {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {N P : strict_complete_distance.{u} R} {φ : M.Hom N.tomatroid_structure_entropy_decomposition_determinant_4}
    (hφ : matroid_structure_entropy_decomposition_determinant_4.Hom.nonvanishing_existence (N := N.todistance_structure_entropy_decomposition_determinant) φ) (ψ : M.Hom P.tomatroid_structure_entropy_decomposition_determinant_4) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.tomatroid_structure_entropy_decomposition_determinant_4.Hom P.tomatroid_structure_entropy_decomposition_determinant_4, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  refine ultrafilter_limit_completeness.base_change_nonempty (fun ι _ B ε hε => ?_) h
  obtain ⟨A, hA⟩ := hφ ι B ε hε
  exact ⟨A, by rwa [ultrafilter_limit_completeness.edist_def_unfold]⟩
theorem rel_join_matrix_adjoint_identity (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)
    (A : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) (B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) : M.rel (A.sub_map_matrix t ⊔ B) B = M.rel A (B.sub_comap_matrix t) := by
  rw [ultrafilter_limit_completeness.rel_sup_right_eq_submodule_relation_properties, ultrafilter_limit_completeness.rel_matrix_transpose_adj]
theorem rel_join_linear_map_adjoint_identity (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι : Type} [Fintype ι] (f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra)
    (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (A.sub_map_by_endomorphism f ⊔ B) B = M.rel A (B.sub_comap_by_endomorphism f) := by
  rw [ultrafilter_limit_completeness.rel_sup_right_eq_submodule_relation_properties, ultrafilter_limit_completeness.rel_square_matrix_adj]
theorem rel_pi_eq_sum_submodule_relation_properties (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    M.rel (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x B) = ∑ j, M.rel (A j) (B j) := by
  exact ultrafilter_limit_completeness.rel_pi_eq_sum_submodule_relation_properties M A B
theorem rel_scaled_by_card (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    M.rel (A.row_at_label ι) (B.row_at_label ι) = Fintype.card ι * M.rel A B := by
  exact ultrafilter_limit_completeness.rel_scaled_by_card M A B
theorem exists_hom_preserving_rel (M : distance_structure_entropy_decomposition_determinant.{u} R) :
    ∃ (N : strict_complete_distance.{u} R) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4), matroid_structure_entropy_decomposition_determinant_4.Hom.nonvanishing_existence (N := N.todistance_structure_entropy_decomposition_determinant) φ ∧
      ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hd, hr⟩ := ultrafilter_limit_completeness.exists_hom_preserving_rel_simple M
  refine ⟨N, φ, fun ι _ B ε hε => ?_, hr⟩
  obtain ⟨A, hA⟩ := hd ι B ε hε
  exact ⟨A, by rwa [ultrafilter_limit_completeness.edist_def_unfold] at hA⟩
theorem exists_hom_preserving_rel_simple (M : distance_structure_entropy_decomposition_determinant.{u} R) : ∃ (N : strict_complete_distance.{u} R) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4),
    ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, -, hr⟩ := exists_hom_preserving_rel M
  exact ⟨N, φ, hr⟩
end distance_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
