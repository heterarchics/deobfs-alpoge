module
public import Proofs.linear_recurrence_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Polynomial

def bounded_solution_existence_height_and_lattice_definitions (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ periodic_zero_pattern (iterate_recurrence N c u0) (P N) (B N M)

def exists_bound_function_height_and_lattice_definitions : Prop := ∃ B : ℕ → ℕ → ℕ, bounded_hitting_time B

def combined_bound_property_height_and_lattice_definitions (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  vanishing_bound_uniform A → uniform_discriminant_bound_height_and_lattice_definitions_3 C → bounded_solution_existence_height_and_lattice_definitions double_factorial_bound_height_and_lattice_definitions (cumulative_bound_sum A C)

def alternative_bound_property (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  vanishing_bound_uniform A → uniform_discriminant_bound_height_and_lattice_definitions_3 C → bounded_hitting_time (final_bound_acn A C)

def conjecture_chain_1_height_and_lattice_definitions : Prop := vanishing_bound_computable → computable_discriminant_bound → computable_bound_exists_height_and_lattice_definitions_2

def conjecture_chain_2_height_and_lattice_definitions : Prop := vanishing_bound_computable → computable_discriminant_bound → list_recurrence_zero_decidable_height_and_lattice_definitions_2

def conjecture_chain_3_height_and_lattice_definitions : Prop := vanishing_bound_computable → computable_discriminant_bound → recurrence_zero_set_characterization_height_and_lattice_definitions_2

def polynomial_vandermonde_uniqueness : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
    Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
    (∀ k < N, weighted_polynomial_eval_sum α P k = 0) → ∀ i, P i = 0

def root_multiplicity_divisibility : Prop :=
  ∀ (F : Type) [Field F] (N : ℕ) (c : Fin N → ℤ) (a : F) (m : ℕ), a ≠ 0 →
    (X - C a) ^ m ∣ (char_poly_from_coeffs N c).map (Int.castRingHom F) →
    ∀ j < m, linear_recurrence N c (fun k => (k : F) ^ j * a ^ k)

def solution_existence_and_uniqueness : Prop :=
  (∀ (N : ℕ) (c u0 : Fin N → ℤ),
      (∀ k : Fin N, iterate_recurrence N c u0 k = u0 k) ∧ linear_recurrence N c (iterate_recurrence N c u0)) ∧
    ∀ (R : Type) [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s t : ℕ → R),
      linear_recurrence N c s → linear_recurrence N c t → (∀ k < N, s k = t k) → s = t

def algebraic_integer_height_bound_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c : Fin N → ℤ), (∀ i, |c i| ≤ M) →
    ∀ x : K, aeval x (char_poly_from_coeffs N c) = 0 → bounded_integral_element_height_and_lattice_definitions (M + 1) x

def simultaneous_rational_approximation_height_and_lattice_definitions_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (m : Fin n → ℕ)
    (b : Fin N → ℤ), Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, bounded_integral_element_height_and_lattice_definitions (M + 1) (α i)) → ∑ i, m i = N → (∀ k, |b k| ≤ M) →
    ∃ (D : K) (P : Fin n → K[X]), D ≠ 0 ∧ bounded_integral_element_height_and_lattice_definitions (factorial_power_bound_height_and_lattice_definitions_3 N M) D ∧
      (∀ i, (P i).degree < m i) ∧
      (∀ i j, bounded_integral_element_height_and_lattice_definitions (factorial_power_bound_height_and_lattice_definitions_3 N M) ((P i).coeff j)) ∧
      ∀ k : Fin N, D * (b k : K) = weighted_polynomial_eval_sum α P k

def vandermonde_uniqueness_implies_rational_approximation : Prop := polynomial_vandermonde_uniqueness → simultaneous_rational_approximation_height_and_lattice_definitions_3

def splitting_and_lifting_existence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c u0 : Fin (N + 1) → ℤ),
    c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    Multiset.card ((char_poly_from_coeffs (N + 1) c).map (Int.castRingHom K)).roots = N + 1 →
    ∃ (n : ℕ) (α : Fin n → K) (D : K) (P : Fin n → K[X]), n ≤ N + 1 ∧ Function.Injective α ∧
      (∀ i, α i ≠ 0) ∧ (∀ i, bounded_integral_element_height_and_lattice_definitions (M + 1) (α i)) ∧
      (∀ x : K, aeval x (char_poly_from_coeffs (N + 1) c) = 0 → ∃ i, α i = x) ∧ D ≠ 0 ∧
      bounded_integral_element_height_and_lattice_definitions (factorial_power_bound_height_and_lattice_definitions_3 (N + 1) M) D ∧ (∀ i, (P i).natDegree < N + 1) ∧
      (∀ i j, bounded_integral_element_height_and_lattice_definitions (factorial_power_bound_height_and_lattice_definitions_3 (N + 1) M) ((P i).coeff j)) ∧
      ∀ k, D * (iterate_recurrence (N + 1) c u0 k : K) = weighted_polynomial_eval_sum α P k

def splitting_lifting_existence_from_hypotheses_chain : Prop :=
  root_multiplicity_divisibility → solution_existence_and_uniqueness → algebraic_integer_height_bound_height_and_lattice_definitions → simultaneous_rational_approximation_height_and_lattice_definitions_3 → splitting_and_lifting_existence

def root_bound_by_coefficient_bound_height_and_lattice_definitions : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : ℝ) (Q : K[X]), Q ≠ 0 → 1 ≤ R →
    (∀ j, bounded_integral_element_height_and_lattice_definitions R (Q.coeff j)) → ∀ k : ℤ, Q.eval (k : K) = 0 → |(k : ℝ)| ≤ R + 1

def log_bound_on_algebraic_elements : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ) (x : Fin n → K), 1 ≤ R →
    (∀ j, bounded_integral_element_height_and_lattice_definitions R (x j)) → height_with_unity_prepended x ≤ Real.log R

def periodic_decomposition_existence_height_and_lattice_definitions_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M L R n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) → (∀ i, bounded_integral_element_height_and_lattice_definitions (M + 1) (α i)) →
    (∀ i, (P i).natDegree < N) → (∀ i j, bounded_integral_element_height_and_lattice_definitions R ((P i).coeff j)) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) → ∀ r < L,
    ∃ (n' : ℕ) (β : Fin n' → K) (Q : Fin n' → K[X]), n' ≤ n ∧ multiplicative_independence_height_and_lattice_definitions β ∧
      (∀ s, Q s ≠ 0) ∧ (∀ s, (Q s).natDegree < N) ∧
      (∀ s, bounded_integral_element_height_and_lattice_definitions (((M + 1) ^ L : ℕ) : ℝ) (β s)) ∧
      (∀ s j, bounded_integral_element_height_and_lattice_definitions (mixed_polynomial_bound N M L R) ((Q s).coeff j)) ∧
      ∀ m, weighted_polynomial_eval_sum α P (L * m + r) = weighted_polynomial_eval_sum β Q m

def eventual_periodicity_of_zeros (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    Module.finrank ℚ K ≤ N.factorial → n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, bounded_integral_element_height_and_lattice_definitions (M + 1) (α i)) → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
    (∀ i, (P i).natDegree < N) →
    (∀ i j, bounded_integral_element_height_and_lattice_definitions (factorial_power_bound_height_and_lattice_definitions_3 N M) ((P i).coeff j)) →
    ∀ r m, r < double_factorial_bound_height_and_lattice_definitions N → composite_bound_abc A C N M < m →
      weighted_polynomial_eval_sum α P (double_factorial_bound_height_and_lattice_definitions N * m + r) = 0 →
      ∀ m', weighted_polynomial_eval_sum α P (double_factorial_bound_height_and_lattice_definitions N * m' + r) = 0

def periodicity_under_hypotheses_height_and_lattice_definitions_3 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), root_bound_by_coefficient_bound_height_and_lattice_definitions → log_bound_on_algebraic_elements →
    periodic_decomposition_existence_height_and_lattice_definitions_3 → vanishing_bound_uniform A → uniform_discriminant_bound_height_and_lattice_definitions_3 C → eventual_periodicity_of_zeros A C

def linear_recurrence_diophantine_bound (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) →
    (∀ i, |u0 i| ≤ M) →
    periodic_zero_pattern (iterate_recurrence (N + 1) c u0) (double_factorial_bound_height_and_lattice_definitions (N + 1))
      (double_factorial_bound_height_and_lattice_definitions (N + 1) * (composite_bound_abc A C (N + 1) M + 1))

def diophantine_bound_under_hypotheses : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), splitting_and_lifting_existence → eventual_periodicity_of_zeros A C →
    linear_recurrence_diophantine_bound A C

def recurrence_shift_when_leading_zero : Prop :=
  ∀ (N : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) = 0 → ∀ k,
    iterate_recurrence (N + 1) c u0 (k + 1) = iterate_recurrence N (fun i => c i.castSucc) (fun i => u0 i.succ) k

def growth_bound_under_hypotheses_height_and_lattice_definitions : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), recurrence_shift_when_leading_zero → linear_recurrence_diophantine_bound A C →
    bounded_solution_existence_height_and_lattice_definitions double_factorial_bound_height_and_lattice_definitions (cumulative_bound_sum A C)

def complexity_bound_from_growth : Prop :=
  ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), bounded_solution_existence_height_and_lattice_definitions P B → bounded_hitting_time fun N M => B N M + P N

def computability_of_key_functions : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ => C q.1 q.2) →
    Computable double_factorial_bound_height_and_lattice_definitions ∧ Computable₂ (cumulative_bound_sum A C) ∧
      Computable₂ (final_bound_acn A C)

def computability_of_recurrence_solver_height_and_lattice_definitions_3 : Prop :=
  Computable fun q : (List ℤ × List ℤ) × ℕ => list_recurrence_height_and_lattice_definitions q.1.1 q.1.2 q.2

def complexity_from_computability : Prop :=
  computability_of_recurrence_solver_height_and_lattice_definitions_3 → ∀ B : ℕ → ℕ → ℕ, Computable₂ B → bounded_hitting_time B → list_recurrence_zero_decidable_height_and_lattice_definitions_2

def computable_skolem_conjecture : Prop :=
  computability_of_recurrence_solver_height_and_lattice_definitions_3 → ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), Computable P → Computable₂ B →
    bounded_solution_existence_height_and_lattice_definitions P B → recurrence_zero_set_characterization_height_and_lattice_definitions_2

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
