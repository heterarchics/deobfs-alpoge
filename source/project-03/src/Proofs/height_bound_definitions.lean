module
public import Proofs.height_lattice_reduction
public import Proofs.uniform_height_bound_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def cons_neg_one_mul (a x : Fin n → K) : Fin (n + 1) → K := Fin.cons (-1) fun i => a i * x i

def height_bound_statement_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (T : Finset (FinitePlace K)) (a x : Fin n → K),
    (∀ i, unit_outside_finite_places T (x i)) → ∑ i, a i * x i = 1 →
    (∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) →
      no_proper_subsum_zero (cons_neg_one_mul a x) ∧
      normalized_place_height (cons_neg_one_mul a x) ≤ Real.log (product_abs_norms_finite_places T) / (Module.finrank ℚ K : ℝ) + 2 * n * height_with_unity_prepended a ∧
      height_with_unity_prepended x ≤ degree_weight_finsupp (cons_neg_one_mul a x) + n * height_with_unity_prepended a

def unit_product_height_bound_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a x : Fin 1 → K), a 0 * x 0 = 1 → height_with_unity_prepended x ≤ height_with_unity_prepended a

def integer_coprime_height_bound : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 1) → ℤ), Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) →
    degree_weight_finsupp (fun i => (a i : ℚ)) = Real.log (sup_norm_integer_vector a) ∧
    normalized_place_height (fun i => (a i : ℚ)) ≤ Real.log (radical_height_and_lattice_definitions (∏ j, (a j).natAbs)) ∧
    (1 : ℝ) ≤ radical_height_and_lattice_definitions (∏ j, (a j).natAbs) ∧ ∀ i, |(a i : ℝ)| ≤ sup_norm_integer_vector a

def degenerate_case_statement : Prop :=
  (∀ a : Fin 2 → ℤ, a 0 + a 1 = 0 → Finset.univ.gcd a = 1 → ∀ i, |a i| = 1) ∧
    Real.log |(discr ℚ : ℝ)| = 0

def auxiliary_bound_A_height_and_lattice_definitions (A : ℕ → ℕ → ℕ → ℕ) (n d : ℕ) : ℕ :=
  A n d 0 + (n.choose 2 + 1) * (2 * n + 1) + n + 1

def auxiliary_bound_B_height_and_lattice_definitions (A : ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * A n 1 0 + n.choose 2 + 1

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
