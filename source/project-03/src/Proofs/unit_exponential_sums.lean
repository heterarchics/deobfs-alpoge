module
public import Proofs.schwarz_lemma_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

section section_start_18

variable {K : Type} [Field K] {k r : ℕ}

def prod_units_pow (γ : Fin k → Kˣ) (n : Fin k → ℤ) : Kˣ := ∏ i, γ i ^ n i

def linear_combination_units (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (n : Fin k → ℤ) : K :=
  ∑ j, a j * (prod_units_pow (β j) n : K)

def ratio_units_indicator (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r)) (j₀ : Fin r) (n : Fin k → ℤ) :
    Fin r → K :=
  fun j => if j ∈ I then ((prod_units_pow (β j) n / prod_units_pow (β j₀) n : Kˣ) : K) else 1

def exponential_sum_function (f : (Fin k → ℤ) → K) : Prop :=
  ∃ (r : ℕ) (a : Fin r → K) (β : Fin r → Fin k → Kˣ), ∀ n, f n = linear_combination_units a β n

end section_start_18

def coset_union_set {k : ℕ} (E : Set (Fin k → ℤ)) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Fin k → ℤ) (H : Fin m → AddSubgroup (Fin k → ℤ)),
    E = {x | ∃ l, x - c l ∈ H l}

def minimal_vanishing_subset {ι R : Type} [AddCommMonoid R] (y : ι → R) (I : Finset ι) : Prop :=
  2 ≤ I.card ∧ (∀ i ∈ I, y i ≠ 0) ∧ ∑ i ∈ I, y i = 0 ∧ ∀ J ⊂ I, J.Nonempty → ∑ i ∈ J, y i ≠ 0

def polynomial_exponential_diophantine {s L D : ℕ} (q : Fin s → ℕ) (C : Fin L → Fin s → ℤ) (C' : Fin L → Fin D → ℤ)
    (b : Fin L → ℤ) (n : Fin s → ℕ) (z : Fin D → ℤ) : Prop :=
  ∀ r, ∑ i, C r i * (q i : ℤ) ^ n i + ∑ d, C' r d * z d = b r

def factorial_power_bound_height_and_lattice_definitions_4 (L H : ℕ) : ℕ := L.factorial * (H + 1) ^ L

def extended_factorial_power_bound (L H : ℕ) : ℕ := (L + 1) * factorial_power_bound_height_and_lattice_definitions_4 L H * (H + 1)

def partial_sum_A (A : ℕ → ℕ) (s : ℕ) : ℕ := ∑ m ∈ Finset.range (s + 1), A m

def exponential_bound_height_and_lattice_definitions (A : ℕ → ℕ) (s G P : ℕ) : ℕ :=
  (2 * G ^ (s + 1) * P ^ (s + 1)) ^ partial_sum_A A s * G

def auxiliary_height_bound_height_and_lattice_definitions (A : ℕ → ℕ) (s L H : ℕ) : ℕ :=
  factorial_power_bound_height_and_lattice_definitions_4 L H + (factorial_power_bound_height_and_lattice_definitions_4 L H).factorial + (s + 2) * exponential_bound_height_and_lattice_definitions A s (extended_factorial_power_bound L H) (H + 1)

def power_bound_height_and_lattice_definitions (A : ℕ → ℕ) (s L H : ℕ) : ℕ := (H + 1) + s * (H + 1) * (H + 1) ^ auxiliary_height_bound_height_and_lattice_definitions A s L H

def composite_bound_height_and_lattice_definitions (A : ℕ → ℕ) (s L D H : ℕ) : ℕ :=
  auxiliary_height_bound_height_and_lattice_definitions A s L H + factorial_power_bound_height_and_lattice_definitions_4 L H +
    L * factorial_power_bound_height_and_lattice_definitions_4 L H * (power_bound_height_and_lattice_definitions A s L H + D * (H + 1) * factorial_power_bound_height_and_lattice_definitions_4 L H)

section section_block

variable {K : Type} [Field K] {N k : ℕ}

def matrix_diagonalizable (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∃ (P : (Matrix (Fin N) (Fin N) K)ˣ) (μ : Fin N → K),
    A = (P : Matrix (Fin N) (Fin N) K) * Matrix.diagonal μ *
      ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K)

def ordered_product_expansion (B : Fin (k + 1) → Matrix (Fin N) (Fin N) K)
    (A : Fin k → (Matrix (Fin N) (Fin N) K)ˣ) (n : Fin k → ℤ) : Matrix (Fin N) (Fin N) K :=
  B 0 * (List.ofFn fun i : Fin k =>
    ((A i ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) * B i.succ).prod

end section_block

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
