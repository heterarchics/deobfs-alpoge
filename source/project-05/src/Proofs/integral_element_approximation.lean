module
public import Proofs.index_type_constructions
public import Proofs.index_type_convenience

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField bounded_height_framework

def roth_subspace_kappa3_eq (d : ℕ) : ℕ := 16 * (d + 1) ^ 2

def exponential_error_bound_height_and_lattice_definitions (F : Type) [Field F] [NumberField F] (d : ℕ) : ℝ :=
  (roth_subspace_kappa3_eq d : ℝ) * (1 + Real.log |(discr F : ℝ)|)

def eval_generator {R : Type} [CommRing R] {N : ℕ} (y : Fin (N - 1) → Fin N → R) (j : Fin N) : R :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun b i : Fin (N - 1) => y b (skip_index_height_and_lattice_definitions j i))

def approximation_by_integral_element_real : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : InfinitePlace F → ℝ, (∀ w, 0 ≤ x w) → ∃ θ : 𝓞 F, ∀ w : InfinitePlace F, |w (θ : F) - x w| ≤ Real.exp (exponential_error_bound_height_and_lattice_definitions F d)

def approximation_by_integral_element_height_and_lattice_definitions_2 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ x : F, ∃ β : 𝓞 F, ∀ w : InfinitePlace F, w (x - (β : F)) ≤ Real.exp (exponential_error_bound_height_and_lattice_definitions F d)

def ideal_element_small_bound : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ U : Ideal (𝓞 F), U ≠ ⊥ → ∃ u ∈ U, u ≠ 0 ∧
    ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (exponential_error_bound_height_and_lattice_definitions F d) * (Ideal.absNorm U : ℝ) ^ ((1 : ℝ) / d)

def partial_fraction_decomposition_bound : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : ι → 𝓞 F) (x : ℤ), (∀ g, V g ≠ 0) → x ≠ 0 →
    (∀ v : FinitePlace F, ∃ g, v ((x : 𝓞 F) : F) ≤ v ((∏ g' ∈ Finset.univ.erase g, V g' : 𝓞 F) : F)) →
    ∃ A : ι → 𝓞 F, ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, V g' = (x : 𝓞 F) ∧
      ∀ g, height_bound_monomial_system.log_house (A g) ≤ ((d : ℝ) + 2) * ∑ g', height_bound_monomial_system.log_house (V g') + negation_vector x + ((Fintype.card ι : ℝ) + 1) * exponential_error_bound_height_and_lattice_definitions F d

def orthogonal_vector_proportionality : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F], 2 ≤ N → ∀ y : Fin (N - 1) → Fin N → F, LinearIndependent F y →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ y b = 0) → ∃ μ : F, μ ≠ 0 ∧ ∀ j, eval_generator y j = μ * ξ j

def height_reduction_two_coordinates : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → ∀ ξ : Fin N → F, ξ ≠ 0 →
    ∃ j₁ j₂ : Fin N, j₁ ≠ j₂ ∧ ξ j₁ ≠ 0 ∧ degree_weight_finsupp ξ ≤ ((N : ℝ) - 1) * degree_weight_finsupp (![ξ j₁, ξ j₂] : Fin 2 → F)

def simultaneous_rational_approximation_height_and_lattice_definitions_2 : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ ξ₁ ξ₂ : 𝓞 F, ξ₁ ≠ 0 →
    ∃ (a cc g s₀ t₀ : 𝓞 F) (M₀ : ℤ) (pair_element : ℕ), pair_element ≤ d ∧ M₀ ≠ 0 ∧ negation_vector M₀ ≤ exponential_error_bound_height_and_lattice_definitions F d ∧
      (M₀ : 𝓞 F) * ξ₁ = g * a ∧ (M₀ : 𝓞 F) * (ξ₂ + (pair_element : 𝓞 F) * ξ₁) = g * cc ∧
      s₀ * a + t₀ * cc = (M₀ : 𝓞 F) ∧ cc ≠ 0 ∧
      (∀ x ∈ [a, cc, s₀, t₀], height_bound_monomial_system.log_house x ≤ degree_weight_finsupp (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) + exponential_error_bound_height_and_lattice_definitions F d) ∧
      height_bound_monomial_system.log_house g ≤ max (height_bound_monomial_system.log_house ξ₁) (height_bound_monomial_system.log_house ξ₂) + exponential_error_bound_height_and_lattice_definitions F d ∧
      (d : ℝ) * degree_weight_finsupp (![(ξ₁ : F), (ξ₂ : F)] : Fin 2 → F) - exponential_error_bound_height_and_lattice_definitions F d ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|

def norm_height_inequality : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ x : 𝓞 F,
    negation_vector (Algebra.norm ℤ x) ≤ (d : ℝ) * height_bound_monomial_system.log_house x ∧
    (x ≠ 0 → ∀ w : InfinitePlace F, -(((d : ℝ) - 1) * height_bound_monomial_system.log_house x) ≤ Real.log (w (x : F)))

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
