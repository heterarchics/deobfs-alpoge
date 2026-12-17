module
public import Proofs.jacobian_hilbert_irreducibility

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.hermitian_matrix_identities

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Fintype

def det_update_col_def {N : ℕ} {μ : Type} (rel : μ → MvPolynomial (Fin N) ℤ) (B : Finset (Fin N)) (e : B → μ) :
    MvPolynomial (Fin N) ℤ :=
  (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i))).det

def integrality_dependence_statement : Prop := prime_ideal_derivations → ∀ (K : Type) [Field K] [CharZero K] (N n : ℕ) (z : Fin N → K)
  (b : Fin (n + 2) → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ) (Δ : MvPolynomial (Fin (n + 2)) ℤ),
  AlgebraicIndependent ℚ (z ∘ b) → (∀ k, IsIntegral (bounded_integral_presentation.adjoin_range_bounded_integral_presentation (z ∘ b)) (z k)) →
  IsIntegrallyClosed (bounded_integral_presentation.adjoin_range_bounded_integral_presentation z) →
  RingHom.ker (aeval (R := ℚ) z) = Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) →
  Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    ∃ r : MvPolynomial (Fin (n + 1)) ℚ, r ≠ 0 ∧ rename (b ∘ Fin.succ) r ∈
      Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪
        {map (Int.castRingHom ℚ) (rename b Δ)} ∪
        {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (det_update_col_def rel B e)})

def height_iteration_integrality : Prop := ∀ G, good_function_structure_probabilistic_independence_bounds G → bounded_integral_presentation.diophantine_height_bounds G → ∀ (g N m : ℕ) (κ : Type) [Fintype κ]
  (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N), N + m + card κ ≤ g → (∀ j, main_estimates_and_descent g (f j)) →
  (∃ r : MvPolynomial (Fin m) ℚ, r ≠ 0 ∧ rename b r ∈ bounded_integral_presentation.lifted_ideal ℚ f) →
    ∃ r : MvPolynomial (Fin m) ℤ, r ≠ 0 ∧ main_estimates_and_descent (G^[9] g) r ∧ rename b r ∈ Ideal.span (Set.range f)

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.hermitian_matrix_identities
