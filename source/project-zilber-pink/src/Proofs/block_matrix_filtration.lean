module
public import Proofs.poly_eval_membership
public import Proofs.basis_polynomial_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
open entropy_decomposition_determinant Polynomial
open additive_combinatorics_sieve.basis_polynomial_construction (basis_polynomial complementary_degree_offset degree_sum_identity basis_polynomial_nat_degree_bound basis_polynomial_reflect linear_poly_coeff_zero linear_poly_coeff_succ linear_poly_pow_natDegree product_linear_poly_natDegree reflect_linear_poly_swap reflect_linear_poly_pow reflect_product_linear_poly_powers coprime_linear_forms_nonvanishing_cross_product linear_form_not_divides_constant multivariate_polynomial_identity_vanishing)

section monotone_column_assignment
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ} (E : h.matrix_family_structure k) (s : Fin k → ℕ)
  (e : ℕ)

def pair_eval (v : Fin k) (a : Fin 2) : L × L := (E.g v a 0, E.g v a 1)

def block_matrix : Matrix (Fin (e + ∑ v, s v)) (Fin e ⊕ (Σ v, Fin (s v))) L := fun r c =>
  Sum.elim (fun j : Fin e => (product_polynomial_from_edges E s * X ^ (j : ℕ)).coeff r)
    (fun p => (basis_polynomial s e (pair_eval E) p).coeff r) c

theorem product_formula_filtration_interpolation : product_polynomial_from_edges E s = ∏ v, linear_poly_from_pair (pair_eval E v 0) ^ s v := rfl

theorem block_matrix_inl_coeff (r : Fin (e + ∑ v, s v)) (j : Fin e) :
    block_matrix E s e r (Sum.inl j) = matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_from_edges E s) e (e + ∑ v, s v) r j := rfl

theorem block_matrix_inr_coeff (r : Fin (e + ∑ v, s v)) (p : Σ v, Fin (s v)) :
    block_matrix E s e r (Sum.inr p) = (basis_polynomial s e (pair_eval E) p).coeff r := rfl

theorem matrix_determinant_decomposition (x : Fin e ⊕ (Σ v, Fin (s v)) → h.W.M.W) :
    multiplicative_action_instance h.W.M.W (block_matrix E s e) x =
      multiplicative_action_instance h.W.M.W (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (product_polynomial_from_edges E s) e (e + ∑ v, s v)) (fun j => x (Sum.inl j)) +
        ∑ p, coeff_scalar_family (e + ∑ v, s v) (basis_polynomial s e (pair_eval E) p) (x (Sum.inr p)) := by
  funext r
  simp only [mulVec_apply_x, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, coeff_scalar_family, block_matrix_inl_coeff, block_matrix_inr_coeff]

end monotone_column_assignment

end additive_combinatorics_sieve.Field.submodule_step_entropy_bounds.filtration_interpolation
