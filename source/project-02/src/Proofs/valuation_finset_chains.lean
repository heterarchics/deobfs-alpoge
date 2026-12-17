import Proofs.valuation_ratio_conditions
import Proofs.ultrametric_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ] {t : Ω}

omit [Fintype ι] in
theorem ratio_set_condition.mono {Φ Φ' : Finset F} {s : ι → F} (h : ratio_set_condition Φ s) (hΦ : Φ ⊆ Φ') : ratio_set_condition Φ' s :=
  ⟨h.1, fun i j => hΦ (h.2 i j)⟩

theorem exists_finset_satisfying {s : ι → F} (hs : s ≠ 0) : ∃ Φ, ratio_set_condition Φ s :=
  ⟨Finset.univ.image fun p : ι × ι => s p.1 / s p.2, hs,
    fun i j => Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩

theorem common_finset_for_two_nonzero_functions {s : ι → F} {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) : ∃ Φ, ratio_set_condition Φ s ∧ ratio_set_condition Φ s' := by
  obtain ⟨Φ, h⟩ := exists_finset_satisfying hs
  obtain ⟨Φ', h'⟩ := exists_finset_satisfying hs'
  exact ⟨Φ ∪ Φ', h.mono Finset.subset_union_left, h'.mono Finset.subset_union_right⟩

theorem good_function_structure_probabilistic_independence_bounds.mono {Φ Φ' : Finset F} {s : ι → F} {σ : F} (h : good_function_structure_probabilistic_independence_bounds L t Φ' s σ) (hΦ : Φ ⊆ Φ') : good_function_structure_probabilistic_independence_bounds L t Φ s σ :=
  ⟨h.1, h.2.1, fun b => let ⟨S, M, r, h₁, h₂, h₃⟩ := h.2.2 b; ⟨S, M, r, h₁, h₂.mono hΦ, h₃⟩⟩

variable {K : Type} [Field K] [Algebra Ω K] {x : K} {B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ}

theorem as_finsupp_single {s : ι → K} (hs : s ≠ 0) : ∃ T : zeta_function_structure K, T.1 = Finset.univ.image s ∧ mk_word s = Finsupp.single T 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
  exact ⟨⟨_, h⟩, rfl, dif_pos h⟩

omit [Fintype ι] in
theorem ring_hom_preserves_nonzero_valuation_implication_chains {F' : Type} [Field F'] (j : F →+* F') {s : ι → F} (hs : s ≠ 0) : j ∘ s ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  exact Function.ne_iff.2 ⟨i, (map_ne_zero j).2 hi⟩

theorem period_matrix_structure.color_count (h : period_matrix_structure L t x B) (C : Sub Ω x) {s : ι → C.F} {s' : κ → C.F} {Φ : Finset C.F} {σ : C.F}
    (hs : ratio_set_condition Φ s) (hs' : ratio_set_condition Φ s') (hσ : good_function_structure_probabilistic_independence_bounds L t Φ s σ) : finrank Ω⟮C.y⟯ C.F *
      B (mk_word (algebraMap C.F K ∘ s')) (mk_word (algebraMap C.F K ∘ s)) = Inter.color_count L t s' s σ := by
  obtain ⟨T, hT, e⟩ := as_finsupp_single (ring_hom_preserves_nonzero_valuation_implication_chains (algebraMap C.F K) hs.1)
  obtain ⟨T', hT', e'⟩ := as_finsupp_single (ring_hom_preserves_nonzero_valuation_implication_chains (algebraMap C.F K) hs'.1)
  rw [e, e']
  exact h T' T C ι κ s s' Φ σ hT.symm hT'.symm hs hs' hσ

end bounded_height_framework.scheme_height_bounds.Inter
