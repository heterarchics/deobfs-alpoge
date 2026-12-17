module
public import Proofs.collinear_cospherical_decomposition_2
public import Proofs.discriminant_height_bound_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.collinear_cospherical_decomposition
open NumberField Module Real diophantine_approximation_height_bounds IntermediateField bounded_height_framework.V.algebraic_independence_bounding
open valuation_height_bounds_4.heights_valuations_kahler valuation_height_bounds_4.mordell_heights_and_laurent_derivatives valuation_height_bounds_4.matrix_filtration_data

def euclidean_plane_large_set_collinear_or_cospherical (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def bounded_points_no_3collinear_no_4cospherical (N : ℕ) : Prop := ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def lift_implies_all_bounds : Prop := ∀ G G' : ℕ → ℕ, level_relation 1 G G' → degree_constrained_height_bound G → fiber_count_bound_heights_valuations_kahler G →
  zero_set_cardinality_bound_heights_valuations_kahler G → euclidean_plane_large_set_collinear_or_cospherical (G' 0) ∧ bounded_points_no_3collinear_no_4cospherical (G' 0)

def height_bound_triple_transform : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b c z : K), a ≠ b → a ≠ c → b ≠ c → z ≠ c →
  ht z ≤ ht (row_update_pair a b c z) + 10 * (1 + ht a + ht b + ht c)

def auxiliary_polynomial_existence_collinear_cospherical_decomposition : Prop := ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ 100 * a * (1 + ht z + J)

def element_separation_bound (G : ℕ → ℕ) : Prop := ∀ (k M : ℕ) (K : Type) [Field K] [NumberField K] (e e' : Fin M → K)
  (T : Set K), M ≤ k → finrank ℚ K ≤ k → distinct_nonzero_tuple e → distinct_nonzero_tuple e' → G k < T.encard → ∃ x ∈ T, (∀ a, x ≠ e a) ∧
    defect_at_b e e' x ≤ (ht x + sum_of_heights_height_bounds_special_sets e + sum_of_heights_height_bounds_special_sets e' + log |(discr K : ℝ)|) / (k + 1) + G k

def triple_with_polynomial_bound (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → is_square_conjugate_pair σ S → bounded_quadratic_roots σ S B → G B < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧
      (∀ i, P.degreeOf i ≤ G B) ∧ {z ∈ row_update_pair a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ G B

def tower_degree_bound_collinear_cospherical_decomposition : Prop := ∀ (n : ℕ) (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    entropy_axioms_full G t y → bounded_bivariate_polynomial G n → bounded_bivariate_polynomial φ n → transcendental_extension_with_trivial_residues_heights_valuations_kahler k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) →
        complexity_degree k E ≤ (n + 2) ^ 9

def square_product_set_bound (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (P : Polynomial (Polynomial F))
  (T : Set (F × F)), Irreducible P → 2 ≤ P.natDegree → bounded_bivariate_polynomial P n → (∀ p ∈ T, P.evalEval p.1 p.2 = 0) →
    (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ G (n + finrank ℚ F)

def quadratic_field_solution_bound (G : ℕ → ℕ) : Prop := ∀ (B : ℕ) (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → is_square_conjugate_pair σ S → bounded_quadratic_roots σ S B → S.encard ≤ G B

def euclidean_subset_decomposition : Prop := ∀ B : ℕ,
  (∀ f : Polynomial ℚ, f.natDegree = 6 → Squarefree f → (mth_root_graph_set 2 f).encard ≤ B) →
    ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S → T ⊆ S → (B + 3 : ℕ) < T.encard →
      (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
        ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def lift_preserves_separation : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → degree_constrained_height_bound G → element_separation_bound G'
def main_conjecture : Prop := mobius_height_control → height_bound_triple_transform → auxiliary_polynomial_existence_collinear_cospherical_decomposition → polynomial_nonvanishing_height → mobius_height_inequality →
  ∀ G G' : ℕ → ℕ, Lift G G' → discriminant_and_height_bound G → element_separation_bound G → triple_with_polynomial_bound G'
def tower_bound_implication : Prop := kaehler_trace_equivalence_heights_valuations_kahler → tower_degree_bound_collinear_cospherical_decomposition
def square_distance_bound_implication : Prop := hensel_lift_power_series_collinear_cospherical_decomposition → transcendental_valuation_bound → tower_degree_bound_collinear_cospherical_decomposition → ∀ G G' : ℕ → ℕ, Lift G G' →
  fiber_count_bound_heights_valuations_kahler G → square_product_set_bound G'
def lift_preserves_cardinality_bound : Prop := mobius_height_control → ∀ G G' : ℕ → ℕ, Lift G G' → triple_with_polynomial_bound G → square_product_set_bound G →
  quadratic_field_solution_bound G'
def complex_implies_euclidean_plane : Prop := sqrt_k_decomposition_exists_valuation_height_bounds_5_2 → number_field_sqrt_k_embedding → quadratic_extension_genus_formula → euclidean_subset_decomposition →
  ∀ G G' : ℕ → ℕ, Lift G G' → zero_set_cardinality_bound_heights_valuations_kahler G → quadratic_field_solution_bound G → euclidean_plane_large_set_collinear_or_cospherical (G' 0)
def numeric_bound_implication : Prop := ∀ N, 8 ≤ N → euclidean_plane_large_set_collinear_or_cospherical N → bounded_points_no_3collinear_no_4cospherical N

end valuation_height_bounds_4.collinear_cospherical_decomposition
