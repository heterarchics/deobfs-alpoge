module

public import Proofs.submodule_dimension_delta

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial

def binomial_falling_matrix (c : ℤ) (b e : ℕ) : Matrix (Fin b) (Fin e) ℤ :=
  Matrix.of fun j n => ((n : ℕ).choose (j : ℕ) : ℤ) * c ^ ((n : ℕ) - j)

def low (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if p.2 < m then 1 else 0

def column_selector_matrix (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix ι (ι × Fin k) ℤ :=
  ite_choice ℤ fun j : ι => (j, m)

variable {A : matroid_structure_entropy_decomposition_determinant_3} {k : ℕ} (F : labeled_edge_structure A k)

def product_polynomial_over_nodes (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ b

def node_polynomial_product_padic_submodule_bound (b i : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ (if w < m then i - b else i)

def shifted_polynomial_power (i : ℕ) (v : Fin k) : ℤ[X] := ((F.node_polynomial_product_step_function_and_node_energy v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i

def submodule_from_vertex (ℓ : Nat.Primes) (𝔟 : integral_element_structure A.M) (b : ℕ) (v : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  A.stab_preserved_under ℓ (𝔟.truncation_submodule (F.E.g v) b)

def closure_approximable_set (ℓ : Nat.Primes) (𝔟 : integral_element_structure A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun v => (submodule_from_vertex F ℓ 𝔟 b v).map (poly_coeff_matrix_matrix_step_filtration_foundations (shifted_polynomial_power F i v) b b)

def submodule_from_exponent (ℓ : Nat.Primes) (𝔟 : integral_element_structure A.M) (b e : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  (A.stab_preserved_under ℓ (𝔟.b e)).map (F.binomial_matrix_step_function_and_node_energy b e)

def submodule_from_node_exponent (ℓ : Nat.Primes) (𝔟 : integral_element_structure A.M) (b e : ℕ) (m : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  (A.stab_preserved_under ℓ (𝔟.b e)).map (binomial_falling_matrix (F.node m) b e)

end spectral_character_approximation.arithmetic_geometry_heights.padic_submodule_bound
