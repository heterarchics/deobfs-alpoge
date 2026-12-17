module

public import Proofs.valuation_integral_inequality
import Proofs.bounded_additive_function_existence

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω] {F : valuation_class_entropy_decomposition_determinant_3 P} {O : growth_class_entropy_decomposition_determinant_3} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type}
  [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

end

theorem valuation_class_entropy_decomposition_determinant_3.exists_extension_with_weighted_bound {P Z Ω : Type} [Fintype Ω] (F : valuation_class_entropy_decomposition_determinant_3 P) (O : growth_class_entropy_decomposition_determinant_3)
    (hF : F.valuation_ordering_property O) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : valuation_class_entropy_decomposition_determinant_3 (P ⊕ Z), G.valuation_ordering_property O ∧ G.preimage_2 Sum.inl = F ∧
      ∀ x : valuation_data_entropy_decomposition_determinant_3 (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.preimage_2 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · obtain ⟨G, hG, h1, h2⟩ := main_implication_framework.exists_extension_when_P_empty F σ hw1
    exact ⟨G, hG O hF, h1, h2⟩
  · have h𝒞 : main_implication_framework.closure_class_structure w fun H => H.valuation_ordering_property O :=
      ⟨fun f h => h.preimage_2 f,
        fun F' σ' hF' => weighted_sum_splitting.mirror_pair_structure.exists_extension_bounded_by ⟨O, F', w, σ', hF', hw, hw1⟩⟩
    obtain ⟨G, hG, h1, h2⟩ := h𝒞.exists_extension_preserving_measure_and_bound F σ hF
    exact ⟨G, hG O fun _ h => h, h1, h2⟩

end entropy_decomposition_determinant
