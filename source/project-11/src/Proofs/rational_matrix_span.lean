import Proofs.height_bound_constructions

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data

namespace matrix_sum_elim

def prodLift_x {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ ℚ) (ν : Matrix (Fin r') σ ℚ) :
    Fin s' ⊕ Fin r' → σ → ℚ :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem span_full_from_vector_decomposition {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ ℚ)
    (ν : Matrix (Fin r') σ ℚ) (h : ∀ z : σ → ℚ, ∃ y y', z =
        Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span ℚ (Set.range (prodLift_x A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end matrix_sum_elim

open matrix_sum_elim in
theorem full_rank_column_selection_from_combined_matrix : matrix_sum_elim := by
  intro σ _ _ s' r' A ν h
  obtain ⟨κ, a, -, h_deformation, hli⟩ := exists_linearIndependent' ℚ (prodLift_x A ν)
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range (prodLift_x A ν ∘ a)) := by
    rw [h_deformation, span_full_from_vector_decomposition A ν h]
  let e : σ ≃ κ := (Pi.basisFun ℚ σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent ℚ
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (prodLift_x A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, prodLift_x]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
