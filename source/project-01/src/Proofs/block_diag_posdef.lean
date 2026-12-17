module
public import Proofs.dual_height_implication
public import Proofs.gauss_sum_norm_inequality
public import Proofs.gaussian_theta_summability_5

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual Matrix Complex
open scoped NNReal

namespace block_matrix_property_preserved

variable {g : ℕ}

abbrev det_and_inverse_germ_bound {α : Type} [Zero α] (τ : Matrix (Fin g) (Fin g) α) : Matrix (Fin (g + g)) (Fin (g + g)) α :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ 0 0 τ)

theorem block_diag_posdef_matrix_quadratic_forms_2 {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) : (fromBlocks A 0 0 A).PosDef := by
  rw [posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨IsHermitian.fromBlocks hA.1 (by simp) hA.1, fun x hx => ?_⟩
  have hnn : ∀ y, 0 ≤ y ⬝ᵥ (A *ᵥ y) := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · simpa using (hA.2 hy).le
  have hx' : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
  rw [hx', fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_dotProduct_sumElim]
  by_cases h1 : x ∘ Sum.inl = 0
  · have h2 : x ∘ Sum.inr ≠ 0 := fun h2 => hx (by
      rw [hx', h1, h2]
      ext i
      cases i <;> rfl)
    have := hA.2 h2
    simp only [star_trivial] at this
    linarith [hnn (x ∘ Sum.inl)]
  · have := hA.2 h1
    simp only [star_trivial] at this
    linarith [hnn (x ∘ Sum.inr)]

theorem block_diagonal_preserves_symmetric_positive_definite {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) : symmetric_positive_definite_complex_matrix (det_and_inverse_germ_bound τ) := by
  refine ⟨?_, ?_⟩
  · show (det_and_inverse_germ_bound τ)ᵀ = det_and_inverse_germ_bound τ
    rw [transpose_reindex, fromBlocks_transpose, hτ.1.eq, transpose_zero]
  · have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (det_and_inverse_germ_bound τ).map Complex.im = det_and_inverse_germ_bound (τ.map Complex.im) := by
      ext i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [Matrix.map_apply, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Complex.zero_im]
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
    exact (block_diag_posdef_matrix_quadratic_forms_2 hτ.2).submatrix finSumFinEquiv.symm.injective

theorem bilinear_form_block_factorization (τ : Matrix (Fin g) (Fin g) ℂ) (z₁ z₂ : Fin g → ℂ) (u₁ sum_problem_instance_parameters : Fin g → ℝ) :
    theta_function_kernel (det_and_inverse_germ_bound τ) (Fin.append z₁ z₂) (Fin.append u₁ sum_problem_instance_parameters) = theta_function_kernel τ z₁ u₁ * theta_function_kernel τ z₂ sum_problem_instance_parameters := by
  simp only [theta_function_kernel, ← Complex.exp_add]
  congr 1
  simp only [dotProduct, mulVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  ring

theorem block_matrix_function_multiplicativity {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) (M : ℕ) (z₁ z₂ : Fin g → ℂ)
    (c : derivation_rank_kernel_structure (g + g) M) :
    theta_series_with_shift_gaussian_theta_transformations_3 M (det_and_inverse_germ_bound τ) (Fin.append z₁ z₂) c =
      theta_series_with_shift_gaussian_theta_transformations_3 M τ z₁ (c.1 ∘ Fin.castAdd g, c.2 ∘ Fin.castAdd g) *
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z₂ (c.1 ∘ Fin.natAdd g, c.2 ∘ Fin.natAdd g) := by
  simp only [eq_zero_gaussian_theta_transformations, rational_point_lattice_term, shifted_lattice_sum]
  rw [tsum_mul_tsum_of_summable_norm (summable_product_norm_unit_shift 0 hτ _ _) (summable_product_norm_unit_shift 0 hτ _ _),
    ← (Fin.appendEquiv g g).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [multiset_product_of_reals, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [← bilinear_form_block_factorization]
  congr 1 <;> funext j <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right, Function.comp_apply]

theorem block_matrix_function_append_decomposition (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin (g + g) ⊕ Fin (g + g) → ℚ) :
    affine_transform (det_and_inverse_germ_bound τ) q = Fin.append (affine_transform τ (Sum.elim (fun j => q (.inl (Fin.castAdd g j)))
                     fun j => q (.inr (Fin.castAdd g j))))
      (affine_transform τ (Sum.elim (fun j => q (.inl (Fin.natAdd g j))) fun j => q (.inr (Fin.natAdd g j)))) := by
  funext i
  simp only [affine_transform, fromCols_mulVec, one_mulVec, Pi.add_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [Fin.append_left, Fin.append_right, Pi.add_apply, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, mulVec,
      dotProduct, Fin.sum_univ_add, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add]

end block_matrix_property_preserved

open block_matrix_property_preserved in
public theorem main_result_48 : single_implication_a_to_b := by
  intro _ inst g τ hτ
  refine ⟨block_diagonal_preserves_symmetric_positive_definite hτ.1, fun M q hM => ?_⟩
  obtain ⟨y₁, κ₁, h₁⟩ := hτ.2 M (Sum.elim (fun j => q (.inl (Fin.castAdd g j))) fun j => q (.inr (Fin.castAdd g j))) hM
  obtain ⟨y₂, κ₂, h₂⟩ := hτ.2 M (Sum.elim (fun j => q (.inl (Fin.natAdd g j))) fun j => q (.inr (Fin.natAdd g j))) hM
  refine ⟨fun c => y₁ (c.1 ∘ Fin.castAdd g, c.2 ∘ Fin.castAdd g) * y₂ (c.1 ∘ Fin.natAdd g, c.2 ∘ Fin.natAdd g),
    κ₁ * κ₂, ?_⟩
  funext c
  rw [block_matrix_function_append_decomposition, block_matrix_function_multiplicativity hτ.1]
  have e₁ := congrFun h₁ (c.1 ∘ Fin.castAdd g, c.2 ∘ Fin.castAdd g)
  have e₂ := congrFun h₂ (c.1 ∘ Fin.natAdd g, c.2 ∘ Fin.natAdd g)
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e₁ e₂ ⊢
  rw [e₁, e₂, map_mul]
  ring

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
