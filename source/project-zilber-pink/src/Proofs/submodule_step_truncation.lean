module
public import Proofs.vojta_integral_functional
public import Proofs.submodule_rank_invariance
public import Proofs.matrix_map_height_identities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace submodule_step_entropy_bounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {k : ℕ}

def sub_step (E : h.matrix_family_structure k) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.left_J_negation (E.g v) e) (matrix_step_filtration_foundations.singletons_iInf fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def sub_infimum (E : h.matrix_family_structure k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  ⨅ v, sub_step E v (n * s v) e

open Polynomial in
def sub_truncate (h : masking_structure L) (q : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin (r - q)) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (toF (matrix_step_filtration_foundations.poly_coeff_matrix_matrix_step_filtration_foundations (X ^ q : (𝓞 L)[X]) (r - q) r)) G

def chain_equals (h : masking_structure L) (i : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub Unit :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.map (toF (matrix_step_filtration_foundations.submodule_finite_support_basis (𝓞 L) (r - i) 0)) (sub_truncate h i G)

theorem toF_eq_identity (e : ℕ) :
    (toF (matrix_step_filtration_foundations.submodule_finite_support_basis (𝓞 L) e 0) : Matrix Unit (Fin e) L) = matrix_step_filtration_foundations.row_vector_from_pair ((0 : L), (1 : L)) e := by
  ext u j
  by_cases hj : (j : ℕ) = 0
  · simp [toF, matrix_step_filtration_foundations.submodule_finite_support_basis, matrix_step_filtration_foundations.row_vector_from_pair, hj]
  · simp [toF, matrix_step_filtration_foundations.submodule_finite_support_basis, matrix_step_filtration_foundations.row_vector_from_pair, hj, zero_pow hj]

end submodule_step_entropy_bounds
end additive_combinatorics_sieve.Field
