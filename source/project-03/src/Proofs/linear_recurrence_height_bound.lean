module
public import Proofs.linear_recurrence_zero_bound
public import Proofs.torsion_height_sign_consistency

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Polynomial

def char_poly_from_coeffs (N : ℕ) (c : Fin N → ℤ) : ℤ[X] :=
  X ^ N - ∑ i : Fin N, C (c i) * X ^ (Fin.rev i : ℕ)

def linear_recurrence {R : Type*} [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s : ℕ → R) : Prop :=
  ∀ k, s (k + N) = ∑ i : Fin N, (c i : R) * s (k + (Fin.rev i : ℕ))

def weighted_polynomial_eval_sum {F : Type*} [Field F] {n : ℕ} (α : Fin n → F) (P : Fin n → F[X]) (k : ℕ) : F :=
  ∑ i, (P i).eval (k : F) * α i ^ k

def bounded_integral_element_height_and_lattice_definitions {K : Type*} [Field K] (R : ℝ) (x : K) : Prop :=
  IsIntegral ℤ x ∧ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R

def periodic_zero_pattern (f : ℕ → ℤ) (L B : ℕ) : Prop :=
  ∀ k k', B < k → B < k' → k % L = k' % L → (f k = 0 ↔ f k' = 0)

def double_factorial_bound_height_and_lattice_definitions (N : ℕ) : ℕ := (power_2d_d_plus_1 N.factorial).factorial

def factorial_power_bound_height_and_lattice_definitions_3 (N M : ℕ) : ℕ := N.factorial * (N ^ N * (M + 1) ^ N) ^ N

def mixed_polynomial_bound (N M L R : ℕ) : ℕ := N ^ 2 * (M + 1) ^ L * (2 * L) ^ N * R

def composed_bound_nm (N M : ℕ) : ℕ :=
  mixed_polynomial_bound N M (double_factorial_bound_height_and_lattice_definitions N) (factorial_power_bound_height_and_lattice_definitions_3 N M)

def double_sum_over_range (A : ℕ → ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), A n N d

def double_sum_two_index (C : ℕ → ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N + 1), ∑ d ∈ Finset.range (N.factorial + 1), C n d

def composite_bound_abc (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  double_sum_over_range A N * (1 + double_factorial_bound_height_and_lattice_definitions N * (M + 1) + N * composed_bound_nm N M +
    double_sum_two_index C N * (M + 2)) + composed_bound_nm N M + 1

def cumulative_bound_sum (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  ∑ N' ∈ Finset.range (N + 1), double_factorial_bound_height_and_lattice_definitions N' * (composite_bound_abc A C N' M + 1) + N

def final_bound_acn (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (N M : ℕ) : ℕ :=
  cumulative_bound_sum A C N M + double_factorial_bound_height_and_lattice_definitions N

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
