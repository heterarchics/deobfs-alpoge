import Proofs.theta_series_quadratic_forms_5

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix
variable {g : ℕ}

abbrev lie_algebra_basis_structure (g : ℕ) := fin_g_coproduct g → ℤ
def closure_transfer_across_spans (a b : lie_algebra_basis_structure g) : ℤ := a ⬝ᵥ J (Fin g) ℤ *ᵥ b
def unit_factor_of_two (m : fin_g_coproduct g → Fin 2) : lie_algebra_basis_structure g := fun i => ((m i : ℕ) : ℤ)
def reindexed_product_function (n : lie_algebra_basis_structure g) : ℤ := ∑ j, n (.inl j) * n (.inr j)

structure zeta_measure_structure {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : lie_algebra_basis_structure g → F) : Prop where
  z0 : ζ 0 = 1
  add_bound_bounded_arithmetic_instances_2 : ∀ a b, ζ (a + b) = ζ a * ζ b
  zeta_val_neg_one : ζ (4 * h ^ 2) = -1
  even : ∀ a, u (-a) = u a
  affine_transform : ∀ a n, u (a + (2 * h) • n) = ζ (4 * h ^ 2 * reindexed_product_function n + 2 * h * closure_transfer_across_spans n a) * u a
  base_case_trivial_2 : ∃ s : (fin_g_coproduct g → Fin 2) → ℤ, ∀ a b c d y : lie_algebra_basis_structure g, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ m : fin_g_coproduct g → Fin 2, ζ (4 * h ^ 2 * s m + 2 * h * closure_transfer_across_spans y (unit_factor_of_two m)) *
      (u (a + y + h • unit_factor_of_two m) * u (b + y + h • unit_factor_of_two m) * u (c + y + h • unit_factor_of_two m) * u (d + y + h • unit_factor_of_two m))
def nonvanishing_on_set_homogeneous_polynomial_nonvanishing {F : Type} [CommRing F] (h : ℤ) (u : lie_algebra_basis_structure g → F) : Prop := ∀ a, ∃ m : lie_algebra_basis_structure g, u (a + h • m) ≠ 0
def unit_coefficient_in_valuation_ring {F : Type} [CommRing F] (l : ℤ) (ζ : ℤ → F) : Prop := ∀ n : ℤ, ζ (32 * l * n) = 1 → l ∣ n
def complex_exponential_at_rational (h : ℕ) (n : ℤ) : ℂ := ex (n / (8 * h ^ 2))
def complex_span_of_rational_lattice (h : ℕ) (τ : triplet_structure g) (a : lie_algebra_basis_structure g) : ℂ := coefficient_true_branch τ fun i => (a i : ℚ) / (2 * h)
def uniform_growth_bound : Prop := ∀ g (h : ℕ), 0 < h → ∀ τ ∈ symm_implies g, zeta_measure_structure h (complex_exponential_at_rational h) (complex_span_of_rational_lattice h τ) ∧ nonvanishing_on_set_homogeneous_polynomial_nonvanishing h (complex_span_of_rational_lattice h τ)

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
def Top (v : Valuation F Γ) (h : ℤ) (u : lie_algebra_basis_structure g → F) (a : lie_algebra_basis_structure g) : Prop := ∀ m : lie_algebra_basis_structure g, v (u (a + h • m)) ≤ v (u a)
def good_function_structure_probabilistic_independence_bounds (v : Valuation F Γ) (l : ℤ) (u : lie_algebra_basis_structure g → F) : Prop :=
  ∀ c : lie_algebra_basis_structure g, v (u (l • c)) ≤ 1 ∧ ∃ m : lie_algebra_basis_structure g, v (u (l • c + (2 * l) • m)) = 1
def valuation_approximately_fixed (v : Valuation F Γ) (σ : F ≃+* F) : Prop :=
  (∀ a, v (σ a) = v a) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
end

end matrix_quadratic_form_bounds.number_theoretic_transfer
