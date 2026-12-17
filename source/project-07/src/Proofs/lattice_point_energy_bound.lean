module
public import Proofs.gowers_sphere_energy_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.lattice_counting_energy_bound
open bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

def four_dim_lattice_point_count_bound (K : ℕ → ℕ) : Prop := ∀ n : ℕ, ∀ X ≥ (1 : ℝ), ∀ (e ζ : Fin 4 → ℤ)
  (T : Finset (Fin 4 → ℤ)), Finset.univ.gcd e = 1 → e ⬝ᵥ ζ = 0 → (∀ i, |(e i : ℝ)| ≤ X ∧ |(ζ i : ℝ)| ≤ X) →
    (∀ y ∈ T, e ⬝ᵥ y = 0 ∧ y ⬝ᵥ (ζ - y) = 0 ∧ ∃ (g : ℤ) (f : Fin 4 → ℤ), y = g • f ∧ f ⬝ᵥ f ≤ e ⬝ᵥ e) →
      (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def four_dim_sumset_energy_bound (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, 0 < m → ∀ (S : Finset (Fin 4 → ℤ))
  (a : (Fin 4 → ℤ) → ℂ), (∀ x ∈ S, x ⬝ᵥ x = m) →
    ∑ y ∈ (S ×ˢ S).image (fun p => p.1 + p.2), ‖∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), a p.1 * a p.2‖ ^ 2 ≤
      K n * (m : ℝ) ^ (1 / (n + 1) : ℝ) * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2

def vector_component_bounds : Prop := ∀ K : ℕ → ℕ, four_dim_lattice_point_count_bound K → diophantine_quadruple_condition fun ε => (K ⌈1 / ε⌉₊ : ℝ)

def sumset_cauchy_schwarz_lemma : Prop := ∀ K : ℝ → ℝ, fourier_coefficient_bound_gowers_sphere_energy_bounds K → four_dim_sumset_energy_bound fun n => ⌈K (1 / (n + 1))⌉₊

end bounded_height_framework.divisor_bound_lattice_geometry.lattice_counting_energy_bound
