module

public import Proofs.implicit_function_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.matrix_reduction_step
open MvPolynomial Module
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field
open Fintype (card)

namespace adjoin_field_generation

variable {ι K : Type} [Field K] [CharZero K]

def restrict_embedding_to_smaller_subalgebra (w : ι → K) (l : ι) : gen w :=
  ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem algebraMap_gen_comp_coe_eq_id (w : ι → K) : algebraMap (gen w) K ∘ restrict_embedding_to_smaller_subalgebra w = w := rfl

theorem gen_of_gen_eq_top (w : ι → K) : gen (restrict_embedding_to_smaller_subalgebra w) = ⊤ := by
  apply IntermediateField.map_injective (gen w).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem gen_is_finite_gen [Fintype ι] (w : ι → K) : (⊤ : IntermediateField ℚ (gen w)).FG := by
  classical
  refine ⟨Finset.univ.image (restrict_embedding_to_smaller_subalgebra w), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact gen_of_gen_eq_top w

omit [CharZero K] in
theorem ring_hom_commutes_with_aeval_adic_valuation_main_theorems {L : Type} [Field L] (f : L →+* K) (x : ι → L) (p : MvPolynomial ι ℤ) :
    f (aeval x p) = aeval (f ∘ x) p := by
  rw [MvPolynomial.map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

end adjoin_field_generation

open adjoin_field_generation in
theorem char_zero_lifting_with_derivations_main : char_zero_lifting_with_derivations := by
  intro hTU h_equivariant_perm σ ν K _ _ _ _ _ _ ρ x' v' ht' hind
  have hzero' := ht'.1
  have hdet' := ht'.2.1
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := restrict_embedding_to_smaller_subalgebra x'
  have hcomp : ι ∘ x₀ = x' := algebraMap_gen_comp_coe_eq_id x'
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [ring_hom_commutes_with_aeval_adic_valuation_main_theorems, hcomp]
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [homogeneous_form_eval_diophantine_approximation_main_2, hzero', map_zero])
  have det_bound_divisibility : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [homogeneous_form_eval_diophantine_approximation_main_2]
  have h_alg_indep_14 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨shift_deriv, homogeneous_poly_deriv_at_zero⟩ := h_equivariant_perm σ ν (gen x') ρ x₀ (gen_of_gen_eq_top x') house_zero_eq_zero_house_function_and_theta_polynomials det_bound_divisibility h_alg_indep_14
  have frame_derivative_formula : (fun s l => ι (shift_deriv s (x₀ l))) = v' := by
    refine hTU σ ν K ρ x' _ v' ?_ ht'
    · obtain ⟨-, -, hδ, hsum⟩ := homogeneous_poly_deriv_at_zero
      refine ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩
      · have h := hδ s t
        simp only at h ⊢
        rw [h]
        split_ifs <;> simp
      · have := congrArg ι (hsum s i)
        rw [map_zero, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, homogeneous_form_eval_diophantine_approximation_main_2]
  refine ⟨gen x', inferInstance, inferInstance, ι, shift_deriv.reindex (Fintype.equivFin σ), x₀,
    (Fintype.equivFin σ).symm, gen_is_finite_gen x', hcomp, fun I => ?_⟩
  rw [wronskian_determinant_diophantine_approximation_framework_2_2, RingHom.map_det, cauchy_determinant, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
  congr 1
  ext a i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Basis.reindex_apply, Function.comp_apply, map_div₀]
  rw [← frame_derivative_formula]
  rfl

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.matrix_reduction_step
