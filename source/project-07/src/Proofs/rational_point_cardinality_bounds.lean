module
public import Proofs.bounded_counting_height
public import Proofs.kahler_differential_rank

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cardinality_bounds_decomposition
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data

def bivariate_polynomial_root_count_bound (K : ℕ → ℕ) : Prop := ∀ n D : ℕ, D ≤ n → ∀ X ≥ (1 : ℝ), ∀ (q : MvPolynomial (Fin 2) ℤ) (h : ℤ)
  (T : Finset (Fin 2 → ℤ)), q.IsHomogeneous D → h ≠ 0 → (∀ a, |(q.coeff a : ℝ)| ≤ X) →
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) →
    (∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ X) ∧ eval z q = h) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def elliptic_curve_rational_point_bound (K : ℕ → ℕ) : Prop := ∀ n : ℕ, ∀ X ≥ (1 : ℝ), ∀ (a b : ℤ) (T : Finset (ℚ × ℚ)),
  4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → |(a : ℝ)| ≤ X → |(b : ℝ)| ≤ X →
    (∀ z ∈ T, |(z.1.num : ℝ)| ≤ X ∧ (z.1.den : ℝ) ≤ X ∧ z.2 ^ 2 = z.1 ^ 3 + a * z.1 + b) →
      (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def polynomial_fiber_finiteness_bound (U : ℕ → ℕ) : Prop := ∀ (n : ℕ) (K : Type) [Field K] [Algebra ℚ K] (P : Polynomial (Polynomial ℚ))
  (t y : K), valuation_height_bounds_4.heights_valuations_kahler.transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K → 2 ≤ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank ℚ K → valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full P t y →
    valuation_height_bounds_4.heights_valuations_kahler.bounded_bivariate_polynomial P n → P.IsPrimitive → {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0}.encard ≤ U n

section def_covering_with_mass_bound
variable {m : ℕ}

def finite_set_cardinality_bound_cardinality_bounds_decomposition (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop := S.card ≤ N

def auxiliary_polynomial_construction_condition (N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (D : ℕ) (q : MvPolynomial (Fin 2) ℤ) (H : Finset ℤ) (φ : (Fin m → ℤ) → Fin 2 → ℤ), D ≤ N ∧
    q.IsHomogeneous D ∧ (∀ a, |(q.coeff a : ℝ)| ≤ X ^ N) ∧
    (¬ ∃ c a b : ℚ, map (Int.castRingHom ℚ) q = C c * (C a * MvPolynomial.X 0 + C b * MvPolynomial.X 1) ^ D) ∧ 0 ∉ H ∧
    (H.card : ℝ) ≤ N * X ^ (1 / (2 * (g + 1)) : ℝ) ∧
    (∀ x ∈ S, (∀ i, |(φ x i : ℝ)| ≤ X ^ N) ∧ eval (φ x) q ∈ H) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def elliptic_curve_rational_points_condition (N : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (a b : ℤ) (φ : (Fin m → ℤ) → ℚ × ℚ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧ |(a : ℝ)| ≤ X ^ N ∧ |(b : ℝ)| ≤ X ^ N ∧
    (∀ x ∈ S, |((φ x).1.num : ℝ)| ≤ X ^ N ∧ ((φ x).1.den : ℝ) ≤ X ^ N ∧
      (φ x).2 ^ 2 = (φ x).1 ^ 3 + a * (φ x).1 + b) ∧ ∀ w, (S.filter fun x => φ x = w).card ≤ N

def polynomial_factorization_condition_cardinality_bounds_decomposition (N : ℕ) (S : Finset (Fin m → ℤ)) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (P : Polynomial (Polynomial ℚ)) (t y : K) (φ : (Fin m → ℤ) → ℚ × ℚ),
    valuation_height_bounds_4.heights_valuations_kahler.transcendental_extension_with_trivial_residues_heights_valuations_kahler ℚ K ∧ 2 ≤ valuation_height_bounds_4.heights_valuations_kahler.kaehler_differential_rank ℚ K ∧ valuation_height_bounds_4.heights_valuations_kahler.entropy_axioms_full P t y ∧
    valuation_height_bounds_4.heights_valuations_kahler.bounded_bivariate_polynomial P N ∧ P.IsPrimitive ∧ (∀ x ∈ S, P.evalEval (φ x).1 (φ x).2 = 0) ∧
    ∀ w, (S.filter fun x => φ x = w).card ≤ N

end def_covering_with_mass_bound

def bounded_height_decomposition_cardinality_bounds_decomposition (M : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ pair_with_step_bound.has_nontrivial_univariate_representative I x) →
    ∃ P : Fin (M n) → Finset (Fin m → ℤ), T ⊆ Finset.univ.biUnion P ∧ ∀ j,
      finite_set_cardinality_bound_cardinality_bounds_decomposition (M n) (P j) ∨ auxiliary_polynomial_construction_condition (M n) n X (P j) ∨ elliptic_curve_rational_points_condition (M n) X (P j) ∨ polynomial_factorization_condition_cardinality_bounds_decomposition (M n) (P j)

def total_piece_count_bound (M K₀ K₁ U : ℕ → ℕ) (n : ℕ) : ℕ :=
  M n * (M n + M n * (M n * K₀ (2 * (n + 1) * M n)) + M n * K₁ ((n + 1) * M n) + M n * U (M n))

def power_product_simplification_2 : Prop := ∀ (K₀ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), bivariate_polynomial_root_count_bound K₀ →
  1 ≤ X → auxiliary_polynomial_construction_condition N g X S → (S.card : ℝ) ≤ N * (N * K₀ (2 * (g + 1) * N)) * X ^ (1 / (g + 1) : ℝ)

def power_exponent_inequality_2 : Prop := ∀ (K₁ : ℕ → ℕ) (m N g : ℕ) (X : ℝ) (S : Finset (Fin m → ℤ)), elliptic_curve_rational_point_bound K₁ →
  1 ≤ X → elliptic_curve_rational_points_condition N X S → (S.card : ℝ) ≤ N * K₁ ((g + 1) * N) * X ^ (1 / (g + 1) : ℝ)

def hilbert_irreducibility_bound : Prop := ∀ (U : ℕ → ℕ) (m N : ℕ) (S : Finset (Fin m → ℤ)), polynomial_fiber_finiteness_bound U →
  polynomial_factorization_condition_cardinality_bounds_decomposition N S → S.card ≤ N * U N

def main_decomposition_theorem_cardinality_bounds_decomposition_2 : Prop := ∀ M K₀ K₁ U : ℕ → ℕ, bounded_height_decomposition_cardinality_bounds_decomposition M → bivariate_polynomial_root_count_bound K₀ →
  elliptic_curve_rational_point_bound K₁ → polynomial_fiber_finiteness_bound U → pair_with_step_bound.bounded_counting_function (total_piece_count_bound M K₀ K₁ U)

def lift_preserves_growth_bound_cardinality_bounds_decomposition : Prop := ∀ G G', Lift G G' → unconditional_height_bound_implicit_height_bound_framework G → bivariate_polynomial_root_count_bound G'

def lift_preserves_elliptic_growth_bound : Prop := ∀ G G', Lift G G' → unconditional_height_bound_implicit_height_bound_framework G → elliptic_curve_rational_point_bound G'

end bounded_height_framework.divisor_bound_lattice_geometry.cardinality_bounds_decomposition
