import Proofs.valuation_finitary_sum_properties

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module

theorem block_diagonal_det_eq_prod_det {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] {R : Type} [CommRing R] (M : ∀ i, Matrix (m i) (m i) R) :
    (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  rw [(Matrix.blockTriangular_blockDiagonal' M).det]
  have h1 : ∀ a, ((Matrix.blockDiagonal' M).toSquareBlock Sigma.fst a).det = (M a).det := by
    intro a
    let e : m a ≃ {x : Σ i, m i // x.1 = a} :=
      { toFun := fun q => ⟨⟨a, q⟩, rfl⟩
        invFun := fun x => cast (congrArg m x.2) x.1.2
        left_inv := fun q => rfl
        right_inv := fun x => by
          obtain ⟨⟨i, q⟩, h⟩ := x
          subst h
          rfl }
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext p q
    simp [e, Matrix.toSquareBlock, Matrix.toSquareBlockProp]
  simp_rw [h1]
  refine Finset.prod_subset (Finset.subset_univ _) fun a _ ha => ?_
  have : IsEmpty (m a) := ⟨fun q => ha (Finset.mem_image.mpr ⟨⟨a, q⟩, Finset.mem_univ _, rfl⟩)⟩
  exact Matrix.det_isEmpty

theorem norm_product_formula_alias_valuation_residue_field_approximation_2 : norm_product_formula_alias_valuation_residue_field_approximation_3 := by
  intro k ι _ _ K _ _ _ α
  classical
  let b : ∀ i, Basis (Fin (Module.finrank k (K i))) k (K i) := fun i => Module.finBasis k (K i)
  let B := Pi.basis b
  rw [Algebra.norm_eq_matrix_det B]
  have hm : Algebra.leftMulMatrix B α = Matrix.blockDiagonal' fun i => Algebra.leftMulMatrix (b i) (α i) := by
    ext ⟨i, p⟩ ⟨j, q⟩
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    simp only [B, Pi.basis_apply, Pi.basis_repr]
    by_cases h : i = j
    · subst h
      rw [Matrix.blockDiagonal'_apply_eq, Algebra.leftMulMatrix_eq_repr_mul]
      simp
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      simp [h]
  rw [hm, block_diagonal_det_eq_prod_det]
  exact Finset.prod_congr rfl fun i _ => (Algebra.norm_eq_matrix_det (b i) (α i)).symm

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
