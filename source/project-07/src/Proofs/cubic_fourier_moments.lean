module
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
open UnitAddTorus MeasureTheory

def fourier_sum_cubic (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) : ℂ :=
  ∑ n ∈ I, a n * mFourier ![n, n ^ 3] t

def pair_sum_count (I : Finset ℤ) (s c : ℤ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin 4 => I).filter fun x => ∑ i, x i = s ∧ ∑ i, x i ^ 3 = c).card

def coefficient_energy (I : Finset ℤ) (a : ℤ → ℂ) : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2

def cubic_count_subpolynomial (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ s c : ℤ,
  (pair_sum_count (Finset.Icc (N : ℤ) (2 * N)) s c : ℝ) ≤ C ε * (N : ℝ) ^ ε

def ternary_form_count_bound (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ s : ℕ, 1 ≤ s → ∀ m : ℤ,
  ({p : ℤ × ℤ × ℤ | 3 * |p.1| ≤ s ∧ 3 * |p.2.1| ≤ s ∧ 3 * |p.2.2| ≤ s ∧
    s * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) + 2 * p.1 * p.2.1 * p.2.2 = m}.ncard : ℝ) ≤ C ε * (s : ℝ) ^ ε

def eight_power_moments_bound (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ a : ℤ → ℂ,
  ∫ t, ‖fourier_sum_cubic (Finset.Icc (-(N : ℤ)) N) a t‖ ^ 8 ≤
    K ε * (N : ℝ) ^ ε * coefficient_energy (Finset.Icc (-(N : ℤ)) N) a ^ 4

def uniform_eight_power_moment_bound : Prop := ∀ (I : Finset ℤ) (a : ℤ → ℂ) (R : ℝ), (∀ s c, (pair_sum_count I s c : ℝ) ≤ R) →
  ∫ t, ‖fourier_sum_cubic I a t‖ ^ 8 ≤ R * coefficient_energy I a ^ 4

def partition_integral_eighth_power_bound : Prop := ∀ (J : ℕ) (I : Finset ℤ) (P : Fin J → Finset ℤ) (a : ℤ → ℂ),
  (∀ j k, j ≠ k → Disjoint (P j) (P k)) → (∀ j, P j ⊆ I) → (∀ n ∈ I, ∃ j, n ∈ P j) →
    ∫ t, ‖fourier_sum_cubic I a t‖ ^ 8 ≤ (J : ℝ) ^ 7 * ∑ j, ∫ t, ‖fourier_sum_cubic (P j) a t‖ ^ 8

def negation_symmetry_torus : Prop := ∀ (I : Finset ℤ) (a : ℤ → ℂ),
  ∫ t, ‖fourier_sum_cubic (I.image fun n => -n) a t‖ ^ 8 = ∫ t, ‖fourier_sum_cubic I (fun n => a (-n)) t‖ ^ 8

def monotonicity_in_set_inclusion : Prop := ∀ (I I' : Finset ℤ) (s c : ℤ), I ⊆ I' → pair_sum_count I s c ≤ pair_sum_count I' s c

def log_inequalities : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
  (((2 * Nat.log 2 N + 3 : ℕ) : ℝ)) ^ 7 ≤ (14 / (ε * Real.log 2) + 3) ^ 7 * (N : ℝ) ^ ε

def construction_from_C : Prop := ∀ C : ℝ → ℝ, cubic_count_subpolynomial C →
  eight_power_moments_bound fun ε => (28 / (ε * Real.log 2) + 3) ^ 7 * max (C (ε / 2)) 0

def interval_difference_bound : Prop := ∀ (N : ℕ) (x : Fin 4 → ℤ), (∀ i, x i ∈ Finset.Icc (N : ℤ) (2 * N)) →
  3 * |x 0 + x 1 - x 2 - x 3| ≤ ∑ i, x i ∧ 3 * |x 0 - x 1 + x 2 - x 3| ≤ ∑ i, x i ∧
    3 * |x 0 - x 1 - x 2 + x 3| ≤ ∑ i, x i ∧
    3 * ((∑ i, x i) * ((x 0 + x 1 - x 2 - x 3) ^ 2 + (x 0 - x 1 + x 2 - x 3) ^ 2 + (x 0 - x 1 - x 2 + x 3) ^ 2) +
      2 * (x 0 + x 1 - x 2 - x 3) * (x 0 - x 1 + x 2 - x 3) * (x 0 - x 1 - x 2 + x 3)) =
      16 * ∑ i, x i ^ 3 - (∑ i, x i) ^ 3

def construction_with_power : Prop := ∀ C : ℝ → ℝ, ternary_form_count_bound C →
  cubic_count_subpolynomial fun ε => max (C ε) 0 * 8 ^ ε

end bounded_height_framework.divisor_bound_lattice_geometry.cubic_moment_bounds
