module

public import Proofs.bounded_admissible_set
public import Proofs.field_ext_property_implies

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rational_approximation_existence_approximation_and_galois_module_lifting {h : masking_structure L} {supported_by_K_only : ℝ} {m0 : ℕ} (hL : entropy_admissibility h supported_by_K_only m0) {ι : Type} [Fintype ι]
    (ℓ : ι → h.W.M.F × h.W.M.F) {R B o δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (log_height_rational_bound : ∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B)
    (hpr : ∀ i, norm_from_origin (proj_onto_set (ℓ i).1) ≤ o ∧ norm_from_origin (proj_onto_set (ℓ i).2) ≤ o) :
    ∃ (mirror_pair_fn : ι → h.W.M.F × h.W.M.F) (I₀ : Finset pair_index_type_entropy_decomposition_determinant), ∀ i,
      (renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ (mirror_pair_fn i).1 ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₀ (mirror_pair_fn i).2) ∧
      (h.IsRat (mirror_pair_fn i).1 (supported_by_K_only * R) (B + supported_by_K_only * R * Real.log (2 * R / δ)) ∧
        h.IsRat (mirror_pair_fn i).2 (supported_by_K_only * R) (B + supported_by_K_only * R * Real.log (2 * R / δ))) ∧
      (dist (mirror_pair_fn i).1 (ℓ i).1 ≤ supported_by_K_only * o + δ ∧ dist (mirror_pair_fn i).2 (ℓ i).2 ≤ supported_by_K_only * o + δ) ∧
      (norm_from_origin (proj_onto_set (mirror_pair_fn i).1) ≤ δ ∧ norm_from_origin (proj_onto_set (mirror_pair_fn i).2) ≤ δ) := by
  classical
  have hc : 0 ≤ supported_by_K_only := by linarith [hL.hundred]
  have hrec : ∀ y : h.W.M.F, h.IsRat y R B → norm_from_origin (proj_onto_set y) ≤ o →
      ∃ (y' : h.W.M.F) (I : Finset pair_index_type_entropy_decomposition_determinant), renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y' ∧
        h.IsRat y' (supported_by_K_only * R) (B + supported_by_K_only * R * Real.log (2 * R / δ)) ∧
        dist y' y ≤ supported_by_K_only * o + δ ∧ norm_from_origin (proj_onto_set y') ≤ δ := by
    intro y hy ho
    obtain ⟨I, hI⟩ := Ext.finite_step_range_condition.field_ext_property_implies hy.fin
    obtain ⟨y', J, -, left_kernel_of_one_minus_eps, hr, hd, hp, -⟩ := hL.approx_ext_supported y R B δ I ∅ hy hI hR hδ hδ1
    have hm : supported_by_K_only * norm_from_origin (proj_onto_set y) ≤ supported_by_K_only * o := mul_le_mul_of_nonneg_left ho hc
    exact ⟨y', I ∪ J, left_kernel_of_one_minus_eps, hr, by linarith, hp⟩
  choose f₁ I₁ h₁ using fun i => hrec (ℓ i).1 (log_height_rational_bound i).1 (hpr i).1
  choose f₂ I₂ h₂ using fun i => hrec (ℓ i).2 (log_height_rational_bound i).2 (hpr i).2
  refine ⟨fun i => (f₁ i, f₂ i), Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i), fun i => ?_⟩
  have s₁ : I₁ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hn⟩
  have s₂ : I₂ i ⊆ Finset.univ.biUnion (fun i => I₁ i ∪ I₂ i) := fun n hn =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hn⟩
  exact ⟨⟨(h₁ i).1.mono s₁, (h₂ i).1.mono s₂⟩, ⟨(h₁ i).2.1, (h₂ i).2.1⟩,
    ⟨(h₁ i).2.2.1, (h₂ i).2.2.1⟩, ⟨(h₁ i).2.2.2, (h₂ i).2.2.2⟩⟩

end spectral_character_approximation.matroid_extension
