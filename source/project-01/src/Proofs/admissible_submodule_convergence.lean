import Proofs.fast_growing_bounds_algebraic_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic Matrix

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → dual_basis_structure_galois_valuation_descent L J₀ → ℂ)

def rational_cast_linear_maps (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  IsLeast {U | (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ h_omega_set L J₀ U} U

def Over (K : IntermediateField ℚ ℂ) (J : Fin n → ℝ) : Prop :=
  J ∈ affine_set L J₀ ∧ ∀ x ∈ span_set L J₀ θ {J}, ∀ i j, x i / x j ∈ K

def integral_finite_representative_set (M : ℕ) (ζ : ℂ) (κ : ℕ) : Prop :=
  ∀ D K, graded_finite_generation D K → ζ ∈ K → ∀ J, Over L J₀ θ K J →
    (∃ γ ∈ tag_of L J₀ M, ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, |a i| ≤ (κ * D) ^ κ) ∧
      rational_cast_linear_maps L J₀ (Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)) (H_det_one γ J)) ∧
    ∀ U (φ : Matrix (Fin n) (Fin n) ℚ), rational_cast_linear_maps L J₀ U J → (∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)) →
      Over L J₀ θ K (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (κ * D) ^ κ ∧ ∀ a : Fin n → ℤ,
        (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def galois_automorphisms_alg_closure : Prop := holds_free_lattice_evaluation fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → dual_basis_structure_galois_valuation_descent L J₀ → ℂ), ∃ ζ,
  cone_data_transcendence_cone_existence L J₀ θ M (sum_lo_sq_times s) ζ ∧ integral_finite_representative_set L J₀ θ M ζ (sum_lo_sq_times s)

end fast_growing_bounds_algebraic
