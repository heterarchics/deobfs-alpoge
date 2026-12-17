module
public import Proofs.gowers_sphere_energy_bounds
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
open UnitAddTorus MeasureTheory bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

def fourier_partial_sum (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) : ℂ :=
  ∑ x ∈ sphere_integer_points d n, a x * mFourier x t

def four_dimensional_bounded_p (K : ℝ → ℝ) : Prop := ∀ p : ℝ, 4 ≤ p → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  ∫ t, ‖fourier_partial_sum 4 n a t‖ ^ p ≤
    (625 * K ε) ^ ((p - 4) / 4) * K ε * (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) * l2_mass_on_sphere 4 n a ^ (p / 2)

def fourier_orthogonality : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ), ∫ t, ‖fourier_partial_sum d n a t‖ ^ 4 ≤ additive_energy d n a

def l2_bessel_inequality : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)),
  ‖fourier_partial_sum d n a t‖ ^ 2 ≤ (sphere_integer_points d n).card * l2_mass_on_sphere d n a

def pair_sum_counting : Prop := ∀ n : ℕ, 1 ≤ n →
  ((sphere_integer_points 4 n).card : ℝ) ^ 4 ≤ 625 * (n : ℝ) ^ 2 * additive_energy 4 n (fun _ => 1)

def dirichlet_interpolation : Prop := ∀ (p : ℝ), 4 ≤ p → ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  ∫ t, ‖fourier_partial_sum d n a t‖ ^ p ≤
    ((sphere_integer_points d n).card * l2_mass_on_sphere d n a) ^ ((p - 4) / 2) * ∫ t, ‖fourier_partial_sum d n a t‖ ^ (4 : ℝ)

def kernel_nonnegativity : Prop := ∀ K : ℝ → ℝ, fourier_coefficient_bound_gowers_sphere_energy_bounds K → ∀ ε > (0 : ℝ), 0 ≤ K ε

def cardinality_Lp_bounds : Prop := ∀ K : ℝ → ℝ, (∀ ε > (0 : ℝ), 0 ≤ K ε) → fourier_coefficient_bound_gowers_sphere_energy_bounds K → four_dimensional_bounded_p K

end bounded_height_framework.divisor_bound_lattice_geometry.hensel_lift_transcendence
