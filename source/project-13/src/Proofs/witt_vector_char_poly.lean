import Proofs.bounded_height_growth_framework
import Proofs.diophantine_approx_height_bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Proofs.height_data_distance
import Proofs.graded_ideal_witt_constructions

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def witt_vector_char_poly_partial_sum {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
