module
public import Proofs.quadratic_field_height_bounds_5
public import Proofs.hensel_embedding_extension

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open NumberField Module Polynomial
open valuation_height_bounds_3.heights_valuations_kahler valuation_height_bounds_3.collinear_cospherical_decomposition

def bivariate_swap_properties : Prop :=
  ∀ (K : Type) [Field K] (G : K[X][X]),
    (∀ n, bounded_bivariate_polynomial G n ↔ G.natDegree ≤ n ∧ (Bivariate.swap G).natDegree ≤ n) ∧
      Bivariate.swap (Bivariate.swap G) = G ∧
      (Irreducible G → Irreducible (Bivariate.swap G)) ∧
      ∀ x y : K, (Bivariate.swap G).evalEval x y = G.evalEval y x

def integer_to_bivariate_lift : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (P : MvPolynomial (Fin 2) ℤ) (n : ℕ), P ≠ 0 →
    (∀ i, P.degreeOf i ≤ n) → ∃ G : K[X][X], G ≠ 0 ∧ bounded_bivariate_polynomial G n ∧
      ∀ x y : K, G.evalEval x y = MvPolynomial.aeval ![x, y] P

def zero_set_cardinality_bound_quadratic_field_height_bounds : Prop :=
  ∀ (K : Type) [Field K] (Z : Set (K × K)) (n N : ℕ),
    (∀ Q : K[X][X], Irreducible Q → bounded_bivariate_polynomial Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N) →
    ∀ G : K[X][X], G ≠ 0 → bounded_bivariate_polynomial G n →
      {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤ (2 * n * N : ℕ)

def main_implication_prop_quadratic_field_height_bounds : Prop := bivariate_swap_properties → zero_set_cardinality_bound_quadratic_field_height_bounds

def quadratic_field_solution_bound (B N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K), finrank ℚ K = 2 →
    is_square_conjugate_pair σ S → bounded_quadratic_roots σ S B → S.encard ≤ N

def lift_preserves_cardinality_bound : Prop :=
  mobius_transform_preserves_structure → bivariate_swap_properties → integer_to_bivariate_lift → zero_set_cardinality_bound_quadratic_field_height_bounds → ∀ B n N N' : ℕ, triple_with_polynomial_bound B n N →
    square_product_set_bound n 2 N' → quadratic_field_solution_bound B (N + 2 * n * (B + N') + 1)

def squarefree_degree6_root_bound (B : ℕ) : Prop :=
  ∀ f : ℚ[X], f.natDegree = 6 → Squarefree f → (mth_root_graph_set 2 f).encard ≤ B

def complex_set_nonreal_bound (B : ℕ) : Prop :=
  ∀ S : Set ℂ, pairwise_rational_distance S → 0 ∈ S → 1 ∈ S → B < {z ∈ S | z.im = 0}.encard →
    {z ∈ S | z.im ≠ 0}.encard ≤ 4

def squarefree_implies_complex_bound : Prop := ∀ B : ℕ, squarefree_degree6_root_bound B → complex_set_nonreal_bound B

def collinear_subset_existence (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, pairwise_rational_distance S → T ⊆ S → B < T.encard → Collinear ℝ T →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ Collinear ℝ T'

def complex_bound_implies_collinear_quadratic_field_height_bounds_2 : Prop := ∀ B : ℕ, complex_set_nonreal_bound B → collinear_subset_existence (B + 1)

def collinear_or_cospherical_subset (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, pairwise_rational_distance S → T ⊆ S → B < T.encard →
    (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
      ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def collinear_implies_collinear_or_cospherical : Prop := ∀ B : ℕ, collinear_subset_existence B → collinear_or_cospherical_subset (B + 1)

def hermitian_form_collinear_or_cospherical : Prop :=
  ∀ (α β a b c d : ℂ) (T : Set ℂ), α ≠ 0 → (a, b, c, d) ≠ (0, 0, 0, 0) →
    (∀ z ∈ T, a * (α * z + β) * starRingEnd ℂ (α * z + β) + b * (α * z + β) +
      c * starRingEnd ℂ (α * z + β) + d = 0) → Collinear ℝ T ∨ EuclideanGeometry.Cospherical T

def involution_fixed_points_quadratic : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → (∃ x, σ x ≠ x) → finrank ℚ K = 2

def complex_large_set_collinear_or_cospherical (N : ℕ) : Prop :=
  ∀ S : Set ℂ, pairwise_rational_distance S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def main_complex_implication : Prop :=
  sqrt_k_decomposition_exists_valuation_height_bounds_5_2 → number_field_sqrt_k_embedding → involution_fixed_points_quadratic → hermitian_form_collinear_or_cospherical → ∀ B N : ℕ,
    quadratic_field_solution_bound B N → collinear_or_cospherical_subset B → complex_large_set_collinear_or_cospherical (B + N + 1)

def euclidean_plane_large_set_collinear_or_cospherical (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S → N < S.encard →
    ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def complex_implies_euclidean_plane : Prop := ∀ N : ℕ, complex_large_set_collinear_or_cospherical N → euclidean_plane_large_set_collinear_or_cospherical N

def bounded_points_no_3collinear_no_4cospherical (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S →
    (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) →
      (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) → S.encard ≤ N

def numeric_bound_implication : Prop :=
  ∀ N : ℕ, euclidean_plane_large_set_collinear_or_cospherical N → bounded_points_no_3collinear_no_4cospherical (N + 7)

end valuation_height_bounds_3.quadratic_field_height_bounds
