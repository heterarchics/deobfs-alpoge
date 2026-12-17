module
public import Proofs.unit_exponential_sums

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def bounded_height_conjecture_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    coset_union_set {n | linear_combination_units a β n = 0}

def bounded_height_implies_conjecture : Prop := subspace_theorem_bound_exists → bounded_height_conjecture_height_and_lattice_definitions

def bounded_solution_property_height_and_lattice_definitions (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      polynomial_exponential_diophantine q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        polynomial_exponential_diophantine q C C' b n' z' ∧ (∀ i, n' i ≤ B s L D H) ∧ ∀ d, |z' d| ≤ B s L D H

def bounded_solution_exists_height_and_lattice_definitions : Prop := ∃ B : ℕ → ℕ → ℕ → ℕ → ℕ, bounded_solution_property_height_and_lattice_definitions B

def bounded_solution_implies_exists : Prop := sum_zero_bound_exists → bounded_solution_exists_height_and_lattice_definitions

def height_function_gives_bound (A : ℕ → ℕ) : Prop := sum_zero_bound_property A → bounded_solution_property_height_and_lattice_definitions (composite_bound_height_and_lattice_definitions A)

def computable_prime_diophantine_pred : Prop :=
  ∀ s L D : ℕ, ComputablePred fun x : (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) ×
      (Fin L → ℤ) =>
    (∀ i, (x.1 i).Prime) ∧ ∃ (n : Fin s → ℕ) (z : Fin D → ℤ),
      polynomial_exponential_diophantine x.1 x.2.1 x.2.2.1 x.2.2.2 n z

def prime_diophantine_implication : Prop := computable_sum_zero_bound_exists_height_and_lattice_definitions_2 → computable_prime_diophantine_pred

def matrix_polynomial_zero_set_property : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N k m : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (G : Fin m → MvPolynomial (Fin N × Fin N) K),
    (∀ i, matrix_diagonalizable (A i : Matrix (Fin N) (Fin N) K)) →
      coset_union_set {n | ∀ l, MvPolynomial.eval (fun x => ordered_product_expansion B A n x.1 x.2) (G l) = 0}

def matrix_polynomial_implication : Prop := subspace_theorem_bound_exists → matrix_polynomial_zero_set_property

def bounded_set_finite_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (B : ℝ), {x : Fin m → K | height_with_unity_prepended x ≤ B}.Finite

def unit_product_valuation_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (γ : ι → Kˣ),
    ∃ T : Finset (FinitePlace K), ∀ e : ι → ℤ, unit_outside_finite_places T ((∏ i, γ i ^ e i : Kˣ) : K)

def constrained_solution_finite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (T : Finset (FinitePlace K)) (r : ℕ) (a : Fin r → K)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {x : Fin r → K | x j₀ = 1 ∧ (∀ j, j ∉ I → x j = 1) ∧ (∀ j ∈ I, unit_outside_finite_places T (x j)) ∧
        minimal_vanishing_subset (fun j => a j * x j) I}.Finite

def bounded_finite_constrained_finite_implication : Prop := subspace_theorem_bound_exists → bounded_set_finite_height_and_lattice_definitions → constrained_solution_finite

def parametrized_solution_finite : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (I : Finset (Fin r)) (j₀ : Fin r), j₀ ∈ I →
      {ρ : Fin r → K | ∃ n : Fin k → ℤ,
        minimal_vanishing_subset (fun j => a j * (prod_units_pow (β j) n : K)) I ∧
          ρ = ratio_units_indicator β I j₀ n}.Finite

def valuation_constrained_parametrized_implication_height_and_lattice_definitions_3 : Prop := unit_product_valuation_bound → constrained_solution_finite → parametrized_solution_finite

def zero_sum_disjoint_partition : Prop :=
  ∀ (R : Type) [AddCommGroup R] (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → R),
    ∑ i, y i = 0 → ∃ P : Finset (Finset ι), (∀ I ∈ P, minimal_vanishing_subset y I) ∧
      (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I

def integer_linear_system_closure_height_and_lattice_definitions_3 : Prop :=
  (∀ (G : Type) [CommGroup G] (k m : ℕ) (γ : Fin m → Fin k → G) (c : Fin m → G),
    coset_union_set {n : Fin k → ℤ | ∀ l, ∏ i, γ l i ^ n i = c l}) ∧
  (∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, coset_union_set (E i)) → coset_union_set (⋃ i, E i)) ∧
  ∀ (k : ℕ) (ι : Type) [Finite ι] (E : ι → Set (Fin k → ℤ)),
    (∀ i, coset_union_set (E i)) → coset_union_set (⋂ i, E i)

def partition_parametrized_closure_implication : Prop :=
  zero_sum_disjoint_partition → parametrized_solution_finite → integer_linear_system_closure_height_and_lattice_definitions_3 → bounded_height_conjecture_height_and_lattice_definitions

def bounded_integer_matrix_scaling_height_and_lattice_definitions_3 : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ M : ℤ, M ≠ 0 ∧ |M| ≤ factorial_power_bound_height_and_lattice_definitions_4 L H ∧
      ∀ (v : Fin L → ℤ) (V : ℕ), (∀ r, |v r| ≤ V) →
        (∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d) →
          ∃ y : Fin D → ℤ, (∀ r, ∑ d, C' r d * y d = M * v r) ∧
            ∀ d, |y d| ≤ L * factorial_power_bound_height_and_lattice_definitions_4 L H * V

def integer_kernel_characterization : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ f : Fin L → Fin L → ℤ, (∀ l r, |f l r| ≤ factorial_power_bound_height_and_lattice_definitions_4 L H) ∧
      ∀ v : Fin L → ℤ, (∀ l, ∑ r, f l r * v r = 0) ↔
        ∃ t : Fin D → ℚ, ∀ r, (v r : ℚ) = ∑ d, (C' r d : ℚ) * t d

def integer_solvability_with_bounds : Prop :=
  ∀ (L D H : ℕ) (C' : Fin L → Fin D → ℤ), (∀ r d, |C' r d| ≤ H) →
    ∃ (M : ℤ) (f : Fin L → Fin L → ℤ), M ≠ 0 ∧ |M| ≤ factorial_power_bound_height_and_lattice_definitions_4 L H ∧
      (∀ l r, |f l r| ≤ factorial_power_bound_height_and_lattice_definitions_4 L H) ∧
      (∀ w : Fin L → ℤ, (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) ↔
        (∀ l, ∑ r, f l r * w r = 0) ∧ ∃ z : Fin D → ℤ, ∀ r, M ∣ w r - ∑ d, C' r d * z d) ∧
      ∀ (w : Fin L → ℤ) (W : ℕ), (∀ r, |w r| ≤ W) →
        (∃ z : Fin D → ℤ, ∀ r, ∑ d, C' r d * z d = w r) →
          ∃ z : Fin D → ℤ, (∀ r, ∑ d, C' r d * z d = w r) ∧
            ∀ d, |z d| ≤ factorial_power_bound_height_and_lattice_definitions_4 L H +
              L * factorial_power_bound_height_and_lattice_definitions_4 L H * (W + D * (H + 1) * factorial_power_bound_height_and_lattice_definitions_4 L H)

def main_implication_chain_height_and_lattice_definitions_3 : Prop := bounded_integer_matrix_scaling_height_and_lattice_definitions_3 → integer_kernel_characterization → integer_solvability_with_bounds

def divisibility_periodic_power : Prop :=
  ∀ (q M : ℤ) (F : ℕ), M ≠ 0 → |M| ≤ F → ∀ n t : ℕ, F ≤ n →
    M ∣ q ^ (n + t * F.factorial) - q ^ n

def exponent_bound_property (A : ℕ → ℕ) : Prop :=
  ∀ (s G P : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ s + 1 →
    ∀ (c : ι → ℤ) (p e : ι → ℕ) (I : Finset ι), (∀ i, |c i| ≤ G) →
      (∀ i, p i = 1 ∨ (p i).Prime) → (∀ i, p i ≤ P) →
      minimal_vanishing_subset (fun i => c i * (p i : ℤ) ^ e i) I →
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
          (p i ≠ p j → e i < exponential_bound_height_and_lattice_definitions A s G P) ∧ (p i = p j → e i < e j + exponential_bound_height_and_lattice_definitions A s G P)

def exponent_bound_from_hypothesis (A : ℕ → ℕ) : Prop := sum_zero_bound_property A → exponent_bound_property A

def exponent_reduction_property : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p e : ι → ℕ) (𝓑 : Finset (Finset ι)) (B m₀ P : ℕ),
    0 < P →
    (∀ I ∈ 𝓑, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → p i ≠ 1 →
      (p i ≠ p j → e i < B) ∧ (p i = p j → e i < e j + B)) →
    ∃ e' : ι → ℕ, (∀ i, e' i ≤ e i ∧ P ∣ e i - e' i ∧ (e' i < e i → m₀ ≤ e' i ∧ p i ≠ 1)) ∧
      (∀ i, p i ≠ 1 → e' i ≤ m₀ + P + Fintype.card ι * B) ∧
      ∀ I ∈ 𝓑, ∃ δ : ℕ, ∀ i ∈ I, e i = e' i + δ ∧ (0 < δ → ∀ j ∈ I, p j = p i)

def solution_bound_property (A : ℕ → ℕ) : Prop :=
  ∀ (s L D H : ℕ) (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ), (∀ i, (q i).Prime) → (∀ i, q i ≤ H) → (∀ r i, |C r i| ≤ H) →
    (∀ r d, |C' r d| ≤ H) → (∀ r, |b r| ≤ H) → ∀ (n : Fin s → ℕ) (z : Fin D → ℤ),
      polynomial_exponential_diophantine q C C' b n z → ∃ (n' : Fin s → ℕ) (z' : Fin D → ℤ),
        polynomial_exponential_diophantine q C C' b n' z' ∧ ∀ i, n' i ≤ auxiliary_height_bound_height_and_lattice_definitions A s L H

def main_theorem_implication_height_and_lattice_definitions (A : ℕ → ℕ) : Prop :=
  integer_solvability_with_bounds → divisibility_periodic_power → zero_sum_disjoint_partition → exponent_bound_property A → exponent_reduction_property →
    solution_bound_property A

def computable_bound_implication (A : ℕ → ℕ) : Prop :=
  solution_bound_property A → integer_solvability_with_bounds → bounded_solution_property_height_and_lattice_definitions (composite_bound_height_and_lattice_definitions A)

def computable_implies : Prop :=
  ∀ B : ℕ × ℕ × ℕ × ℕ → ℕ, Computable B →
    bounded_solution_property_height_and_lattice_definitions (fun s L D H => B (s, L, D, H)) → computable_prime_diophantine_pred

def computable_bound_function : Prop :=
  ∀ A : ℕ → ℕ, Computable A →
    Computable fun x : ℕ × ℕ × ℕ × ℕ => composite_bound_height_and_lattice_definitions A x.1 x.2.1 x.2.2.1 x.2.2.2

def algebraic_closure_property_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ),
    (∀ c : K, exponential_sum_function (fun _ : Fin k → ℤ => c)) ∧
    (∀ (i : Fin k) (μ : Kˣ), exponential_sum_function (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K))) ∧
    (∀ f g : (Fin k → ℤ) → K, exponential_sum_function f → exponential_sum_function g → exponential_sum_function (f + g)) ∧
    ∀ f g : (Fin k → ℤ) → K, exponential_sum_function f → exponential_sum_function g → exponential_sum_function (f * g)

def matrix_eval_property : Prop :=
  ∀ (K : Type) [Field K] (N k : ℕ) (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ),
    (∀ i, matrix_diagonalizable (A i : Matrix (Fin N) (Fin N) K)) →
      ∀ G : MvPolynomial (Fin N × Fin N) K,
        exponential_sum_function fun n => MvPolynomial.eval (fun x => ordered_product_expansion B A n x.1 x.2) G

def matrix_from_algebraic_implication : Prop := algebraic_closure_property_height_and_lattice_definitions → matrix_eval_property


def number_field_height_bound_height_and_lattice_definitions (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r k : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ),
    (∀ j i, unit_outside_finite_places T (β j i : K)) → ∀ n, linear_combination_units a β n = 0 →
      ∃ P : Finset (Finset (Fin r)),
        (∀ I ∈ P, minimal_vanishing_subset (fun j => a j * (prod_units_pow (β j) n : K)) I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ (∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I) ∧
        ∀ I ∈ P, ∀ j₀ ∈ I, ∀ j ∈ I,
          height_with_unity_prepended ![((prod_units_pow (β j) n / prod_units_pow (β j₀) n : Kˣ) : K)] ≤
            A (I.card - 1) d * (1 + ∑ j' ∈ I, height_with_unity_prepended ![a j' / a j₀] +
              Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T))

def height_bound_from_hypothesis_height_and_lattice_definitions (A : ℕ → ℕ → ℕ) : Prop := subspace_theorem_bound_property A → number_field_height_bound_height_and_lattice_definitions A

def unit_height_bound (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), Module.finrank ℚ K = d →
    ∀ (T : Finset (FinitePlace K)) (r : ℕ) (a x : Fin r → K) (I : Finset (Fin r)) (j₀ : Fin r),
    j₀ ∈ I → x j₀ = 1 → (∀ j ∈ I, unit_outside_finite_places T (x j)) →
    minimal_vanishing_subset (fun j => a j * x j) I → ∀ j ∈ I,
      height_with_unity_prepended ![x j] ≤ A (I.card - 1) d * (1 + ∑ j' ∈ I, height_with_unity_prepended ![a j' / a j₀] +
        Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T))

def prop_implication_of_conditions (A : ℕ → ℕ → ℕ) : Prop := subspace_theorem_bound_property A → unit_height_bound A

def prop_triple_implication_height_and_lattice_definitions (A : ℕ → ℕ → ℕ) : Prop :=
  zero_sum_disjoint_partition → unit_height_bound A → number_field_height_bound_height_and_lattice_definitions A

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
