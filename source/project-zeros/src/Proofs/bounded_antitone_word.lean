module

public import Proofs.entropy_step_convolution
public import Proofs.convex_cone_partial_sums
public import Proofs.padic_matrix_height_bounds_2

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

def sub_step {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (v : Fin k) (a : ℤ) (e : ℕ) : A.M.Sub (Fin e) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.map (matrix_step_filtration_foundations.matrix_from_poly_coeffs (E.g v) e) (matrix_step_filtration_foundations.singletons_iInf fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def sub_infimum {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.M.Sub (Fin e) :=
  ⨅ v, sub_step E v (n * s v) e

structure bounded_antitone_word {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (s : Fin k → ℕ) (W : ℤ → A.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, A.sub_module_closure_inductive (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

end additive_combinatorics_sieve
