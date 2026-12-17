module

public import Proofs.distance_structure_axioms
public import Proofs.submodule_decomposition
public import Proofs.surjective_module_homomorphism
import Proofs.ultrafilter_limit_ennreal

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R] (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem rel_triangle_inequality_modular_lattice_metric_3 (A B C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := ultrafilter_limit_completeness.rel_triangle_inequality_modular_lattice_metric_3 M A B C
theorem rel_meet_le (A B C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := ultrafilter_limit_completeness.rel_meet_le M A B C
theorem rel_join_le (A B C : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := ultrafilter_limit_completeness.rel_join_le M A B C
theorem rel_le_of_monotone_val_preserving (t : Matrix κ ι R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  ultrafilter_limit_completeness.rel_le_of_monotone_val_preserving M t A B
theorem rel_comap_le_ultrafilter_limit_completeness_2 (t : Matrix κ ι R) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) : M.rel (A.reindex_T t) (B.reindex_T t) ≤ M.rel A B :=
  ultrafilter_limit_completeness.rel_comap_le_ultrafilter_limit_completeness_2 M t A B
end distance_structure_entropy_decomposition_determinant
namespace distance_structure_entropy_decomposition_determinant
variable {R : Type} [CommRing R]
theorem uniform_rank_formula (M : distance_structure_entropy_decomposition_determinant.{u} R) (h : M.distance_completeness) : ∃ (N : strict_complete_distance.{u} R) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := ultrafilter_limit_completeness.uniform_rank_formula M h
def _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2.Hom.hom_dense_approximation {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {N : distance_structure_entropy_decomposition_determinant.{u} R} (φ : M.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) : Prop :=
  ∀ ι [Fintype ι] (B : N.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem distance_completeness.full_limit_construction {M : distance_structure_entropy_decomposition_determinant.{u} R} (h : M.distance_completeness) {ι : Type} [Fintype ι]
    (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (ultrafilter_limit_completeness.full_limit_construction h (ultrafilter_limit_completeness.cauchy_seq_iff_rel_epsilon.2 hA)).imp fun _ => ultrafilter_limit_completeness.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.1
theorem cauchy_implies_convergent {M : distance_structure_entropy_decomposition_determinant.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.distance_completeness :=
  ultrafilter_limit_completeness.cauchy_implies_convergent fun ι _ A hA => (h ι A (ultrafilter_limit_completeness.cauchy_seq_iff_rel_epsilon.1 hA)).imp fun _ => ultrafilter_limit_completeness.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2
theorem _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2.Hom.hom_dense_approximation.embedding_difference_extension {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {N P : strict_complete_distance.{u} R} {φ : M.Hom N.tomatroid_structure_entropy_decomposition_determinant_2}
    (hφ : matroid_structure_entropy_decomposition_determinant_2.Hom.hom_dense_approximation (N := N.todistance_structure_entropy_decomposition_determinant) φ) (ψ : M.Hom P.tomatroid_structure_entropy_decomposition_determinant_2) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom P.tomatroid_structure_entropy_decomposition_determinant_2, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := ultrafilter_limit_completeness.base_ring_aut_lifts hφ h
theorem rel_matrix_join_adjoint (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra)
    (A : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) (B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) : M.rel (A.sub_matrix_map t ⊔ B) B = M.rel A (B.sub_matrix_comap t) :=
  (ultrafilter_limit_completeness.rel_sup_right M _ B).trans (ultrafilter_limit_completeness.rel_matrix_map_adjunction M t A B)
theorem rel_map_join_adjoint (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι : Type} [Fintype ι] (f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    M.rel (A.map_algEndo f ⊔ B) B = M.rel A (B.comap_algEndo f) :=
  (ultrafilter_limit_completeness.rel_sup_right M _ B).trans (ultrafilter_limit_completeness.rel_map_eq_rel_map_inv M f A B)
theorem rel_pi_sum_decomposition (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι) :
    M.rel (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod B) = ∑ j, M.rel (A j) (B j) := ultrafilter_limit_completeness.rel_pi_sum_decomposition M A B
theorem rel_copy_card_scaling (M : distance_structure_entropy_decomposition_determinant.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) :
    M.rel (A.prodLift_x ι) (B.prodLift_x ι) = Fintype.card ι * M.rel A B := ultrafilter_limit_completeness.rel_copy_card_scaling M A B
theorem exists_isometric_embedding_submodule_relation_properties (M : distance_structure_entropy_decomposition_determinant.{u} R) :
    ∃ (N : strict_complete_distance.{u} R) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2), matroid_structure_entropy_decomposition_determinant_2.Hom.hom_dense_approximation (N := N.todistance_structure_entropy_decomposition_determinant) φ ∧
      ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := ultrafilter_limit_completeness.matrix_spanning_det_nonzero M
theorem matrix_spanning_det_nonzero (M : distance_structure_entropy_decomposition_determinant.{u} R) : ∃ (N : strict_complete_distance.{u} R) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2),
    ∀ ι [Fintype ι] (A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  let ⟨N, φ, h⟩ := M.exists_isometric_embedding_submodule_relation_properties
  ⟨N, φ, h.2⟩
end distance_structure_entropy_decomposition_determinant

end entropy_decomposition_determinant
