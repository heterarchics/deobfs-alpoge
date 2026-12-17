import Proofs.unimodular_basis_transform

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem basis_transfer_under_injective_map {M E : Type} [AddCommGroup M] [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Basis (Fin n) ℤ M) (frame_derivative_formula : LinearIndependent ℝ (ψ ∘ v))
    (b' : Fin n → E) (h_deformation : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range (ψ ∘ v))) :
    ∃ e : Basis (Fin n) ℤ M, ∀ j, ψ (e j) = b' j := by
  have hR : Submodule.span ℝ (Set.range b') = Submodule.span ℝ (Set.range (ψ ∘ v)) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), h_deformation, Submodule.span_span_of_tower]
  have hb : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hR, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.1 frame_derivative_formula)
  have hU : upper_triangular_ones (1 : Matrix (Fin n) (Fin n) ℤ) :=
    ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne hij.ne⟩
  obtain ⟨e, he⟩ := basis_from_unimodular_transform ψ hψ v b' hb h_deformation 1 hU
  refine ⟨e, fun j => ?_⟩
  rw [he j]
  simp [Matrix.one_apply]

end bounded_height_framework.algebraic_number_theory_minkowski
