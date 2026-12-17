module

public import Proofs.integral_sum_val_inequality
import Proofs.monotone_valuation_extension

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  {F : valuation_class_entropy_decomposition_determinant_2 P} {O : growth_class_entropy_decomposition_determinant_2} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

theorem valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.convex_combination_bound_exists (hF : F.valuation_data_structure_bounded_ackermann_dependence_framework O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), G.valuation_data_structure_bounded_ackermann_dependence_framework O ∧ G.reindex_T Sum.inl = F ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.reindex_T (Sum.elim id (σ ω))).val x := by
  inhabit P
  exact weighted_sum_splitting_2.mirror_pair_structure.extension_dominates_weighted_entropy ⟨O, F, w, σ, hF, hw, hw1⟩
end

theorem valuation_class_entropy_decomposition_determinant_2.convex_combination_bound_exists_fintype {P Z Ω : Type} [Fintype Ω] (F : valuation_class_entropy_decomposition_determinant_2 P) (O : growth_class_entropy_decomposition_determinant_2) (hF : F.valuation_data_structure_bounded_ackermann_dependence_framework O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : valuation_class_entropy_decomposition_determinant_2 (P ⊕ Z), G.valuation_data_structure_bounded_ackermann_dependence_framework O ∧ G.reindex_T Sum.inl = F ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.reindex_T (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact (main_implication_framework.exists_gaussian_extension_with_support F σ hw1).imp fun _ h => ⟨h.1 O hF, h.2⟩
  have fin : main_implication_framework.entropy_class w fun G => G.valuation_data_structure_bounded_ackermann_dependence_framework O :=
    ⟨fun f h => valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.reindex_T h f, fun F σ h => valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.convex_combination_bound_exists h hw hw1 σ⟩
  exact (fin.entropy_class_open_set_extension F σ hF).imp fun _ h => ⟨h.1 O fun _ hH => hH, h.2⟩

end entropy_decomposition_determinant
