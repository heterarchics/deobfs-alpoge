module
public import Proofs.homogeneous_system_bounds
public import Proofs.bilinear_homogeneous_system

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development

open MvPolynomial Module effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

namespace linear_independent_determinant_nonzero

theorem exists_nonzero_vandermonde_det {K : Type} [Field K] {κ : Type} [Fintype κ] {m : ℕ} (w : Fin m → κ → K)
    (hw : LinearIndependent K w) : ∃ I : Fin m → κ, (Matrix.of fun j i => w j (I i)).det ≠ 0 := by
  classical
  set A : Matrix (Fin m) κ K := Matrix.of w
  obtain ⟨s, a, -, h_deformation, hli⟩ := exists_linearIndependent' K A.col
  have hrank : finrank K (Submodule.span K (Set.range A.col)) = m := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hw).trans (Fintype.card_fin m)
  have : Finite s := hli.finite
  let : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = m := by
    rw [← finrank_span_eq_card hli, h_deformation, hrank]
  let σ : Fin m ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hcols : LinearIndependent K (Matrix.of fun j i => w j ((a ∘ σ) i)).col :=
    hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end linear_independent_determinant_nonzero

theorem linear_independence_span_condition_main : linear_independent_determinant_nonzero := by
  intro K _ κ _ q z y
  refine ⟨fun p => bilinear_form_is_homogeneous z y p, fun hind j => ?_⟩
  obtain ⟨I, hI⟩ := linear_independent_determinant_nonzero.exists_nonzero_vandermonde_det _ hind
  set A : Matrix (Fin (q + 1)) (Fin (q + 1)) K :=
    Matrix.of fun a b => (Fin.cons z y : Fin (q + 1) → κ → K) a (I b)
  have det_bound_divisibility : A.det ≠ 0 := hI
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact det_bound_divisibility (Matrix.det_eq_zero_of_row_eq_zero 0 fun b => by simp [A, h])
  rw [variable_expression_via_inverse_matrix z y I A⁻¹ (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr det_bound_divisibility)) hi j]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end bounded_height_framework.decomposition_data_divisor_weight_renamings.main_development
