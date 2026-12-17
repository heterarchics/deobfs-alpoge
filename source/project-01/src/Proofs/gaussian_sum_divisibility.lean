import Proofs.theta_series_quadratic_forms_5

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix
variable {g : ℕ}

abbrev finite_index_full_lattice (g : ℕ) := fin_g_coproduct g → ℤ
def card_product_bound_T (a b : finite_index_full_lattice g) : ℤ := a ⬝ᵥ J (Fin g) ℤ *ᵥ b
def subfield_bounded_by_D_w (m : fin_g_coproduct g → Fin 2) : finite_index_full_lattice g := fun i => ((m i : ℕ) : ℤ)
def sign_of_bool (n : finite_index_full_lattice g) : ℤ := ∑ j, n (.inl j) * n (.inr j)

structure graded_system {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : finite_index_full_lattice g → F) : Prop where
  z0 : ζ 0 = 1
  add_le_pow_succ : ∀ a b, ζ (a + b) = ζ a * ζ b
  zeta_val_neg_one : ζ (4 * h ^ 2) = -1
  even : ∀ a, u (-a) = u a
  affine_transform : ∀ a n, u (a + (2 * h) • n) = ζ (4 * h ^ 2 * sign_of_bool n + 2 * h * card_product_bound_T n a) * u a
  taylor_product_expansion : ∃ s : (fin_g_coproduct g → Fin 2) → ℤ, ∀ a b c d y : finite_index_full_lattice g, a + b + c + d + (2 : ℤ) • y = 0 →
    2 ^ g * (u a * u b * u c * u d) = ∑ m : fin_g_coproduct g → Fin 2, ζ (4 * h ^ 2 * s m + 2 * h * card_product_bound_T y (subfield_bounded_by_D_w m)) *
      (u (a + y + h • subfield_bounded_by_D_w m) * u (b + y + h • subfield_bounded_by_D_w m) * u (c + y + h • subfield_bounded_by_D_w m) * u (d + y + h • subfield_bounded_by_D_w m))
def injective_family_def {F : Type} [CommRing F] (h : ℤ) (u : finite_index_full_lattice g → F) : Prop := ∀ a, ∃ m : finite_index_full_lattice g, u (a + h • m) ≠ 0
def is_primitive_matrix {F : Type} [CommRing F] (l : ℤ) (ζ : ℤ → F) : Prop := ∀ n : ℤ, ζ (32 * l * n) = 1 → l ∣ n
def complex_exponential_at_rational (h : ℕ) (n : ℤ) : ℂ := ex (n / (8 * h ^ 2))
def theta_function_evaluation_at_scaled_point (h : ℕ) (τ : valuation_ring_structure g) (a : finite_index_full_lattice g) : ℂ := coefficient_true_branch τ fun i => (a i : ℚ) / (2 * h)
def transcendence_basis_derivation_transfer : Prop := ∀ g (h : ℕ), 0 < h → ∀ τ ∈ symm_implies g, graded_system h (complex_exponential_at_rational h) (theta_function_evaluation_at_scaled_point h τ) ∧ injective_family_def h (theta_function_evaluation_at_scaled_point h τ)

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
def Top (v : Valuation F Γ) (h : ℤ) (u : finite_index_full_lattice g → F) (a : finite_index_full_lattice g) : Prop := ∀ m : finite_index_full_lattice g, v (u (a + h • m)) ≤ v (u a)
def good_basis_data (v : Valuation F Γ) (l : ℤ) (u : finite_index_full_lattice g → F) : Prop :=
  ∀ c : finite_index_full_lattice g, v (u (l • c)) ≤ 1 ∧ ∃ m : finite_index_full_lattice g, v (u (l • c + (2 * l) • m)) = 1
def galois_ramification_condition (v : Valuation F Γ) (σ : F ≃+* F) : Prop :=
  (∀ a, v (σ a) = v a) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
end

end matrix_quadratic_form_bounds.number_theoretic_transfer
