module
public import Proofs.theta_series_shift_2

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial

variable {g : ℕ}

def denominator_block (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def numerator_block (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) *
    (denominator_block γ τ)⁻¹

def congruent_identity_mod_n {ι : Type} [DecidableEq ι] (n : ℕ) (γ : Matrix ι ι ℤ) : Prop :=
  ∀ i j, (n : ℤ) ∣ (γ - 1) i j

def theta_proportional_gaussian_theta_transformations_2 (M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ theta_series_zero_linear_term M τ' = κ • theta_series_zero_linear_term M τ

def level_M_symplectic_condition (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  γ ∈ symplecticGroup (Fin g) ℤ ∧ ∀ σ, symmetric_positive_definite_complex_matrix σ → theta_proportional_gaussian_theta_transformations_2 M σ (numerator_block γ σ)

variable (g) in
def theta_evaluation_map (M : ℕ) :
    MvPolynomial (derivation_rank_kernel_structure g M) ℂ →ₐ[ℂ]
      (ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} → ℂ) :=
  aeval fun c p => p.1 * theta_series_zero_linear_term M p.2.1 c

variable (g) in
def theta_ideal (M : ℕ) : Ideal (MvPolynomial (derivation_rank_kernel_structure g M) ℂ) :=
  RingHom.ker (theta_evaluation_map g M)

variable (g) in
abbrev theta_coordinate_ring (M : ℕ) := MvPolynomial (derivation_rank_kernel_structure g M) ℂ ⧸ theta_ideal g M

def lift_fin4_to_finM (M : ℕ) [NeZero M] (u : (Fin g → Fin 4) × (Fin g → Fin 4)) :
    derivation_rank_kernel_structure g M :=
  (fun j => Fin.ofNat M (M / 4 * (u.1 j : ℕ)), fun j => Fin.ofNat M (M / 4 * (u.2 j : ℕ)))

def mod2_compatibility
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) : Prop :=
  ∀ v j, ((s v).1 j : ℕ) % 2 = v.1 j ∧ ((s v).2 j : ℕ) % 2 = v.2 j

def theta_product_polynomial (M : ℕ) [NeZero M]
    (s : (Fin g → Fin 2) × (Fin g → Fin 2) → (Fin g → Fin 4) × (Fin g → Fin 4)) :
    MvPolynomial (derivation_rank_kernel_structure g M) ℂ :=
  ∏ v, X (lift_fin4_to_finM M (s v))

end bounded_height_framework_2.gaussian_theta_transformations

