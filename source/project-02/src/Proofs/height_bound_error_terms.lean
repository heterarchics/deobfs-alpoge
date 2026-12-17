module
public import Proofs.auxiliary_height_bounds
public import Proofs.iterated_power_growth_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open diophantine_approximation_height_bounds NumberField Height MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def height_bound_property_number_field_approximation_and_witt_vectors (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_number_field_structure (2 ^ 2 ^ g) (ρ i)) → ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), trivial_square_zero_spec ρ x v →
      bounded_algebraic_dependence (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, cauchy_determinant x v (a w) ≠ 0) → (∀ w, cauchy_determinant x v (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def height_bound_with_explicit_error : Prop := height_bound_property_number_field_approximation_and_witt_vectors fun g => sub_fin_succ 3 (10 ^ 15 * (g + 1) ^ 5)

def height_bound_pair_number_field_approximation_and_witt_vectors : Prop :=
  auxiliary_integer_sum_zero_bound (fun g => sub_fin_succ 3 (10 ^ 18 * (g + 1) ^ 10)) fun g => sub_fin_succ 4 (10 ^ 18 * (g + 1) ^ 10)

end bounded_height_framework.V.four_distinct_indices
