module
public import Proofs.bivariate_poly_degree_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
open Polynomial

namespace bivariate_expansion

lemma univariate_to_bivariate_expansion (G : ℚ[X][X]) : half_module_hom G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support,
    MvPolynomial.C ((G.coeff i).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i := by
  unfold half_module_hom
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]

lemma monomial_total_degree_bound_bivariate_expansion (c : ℚ) (i j : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X 0 ^ j * MvPolynomial.X (1 : Fin 2) ^ i).totalDegree ≤ i + j := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  omega

end bivariate_expansion

open bivariate_expansion in
theorem total_degree_bound_holds : bivariate_expansion := by
  intro G r hG
  rw [univariate_to_bivariate_expansion]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (monomial_total_degree_bound_bivariate_expansion _ i j).trans ?_
  by_contra h
  exact (mem_support_iff.mp hj) (hG i j (not_le.mp h))

end bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations
