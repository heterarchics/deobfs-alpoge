module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_3

open Matrix

def congr {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  (U.map ((↑) : ℤ → ℝ))ᵀ * Y * U.map ((↑) : ℤ → ℝ)

def lll_decomposition_exists_lattice_reduction_congruence_3 : Prop :=
  ∀ (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ), Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

def quotient_norm_decomposition : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      (∀ i j, i ≤ j → congr U Y i i ≤ congr U Y j j) ∧
      (∀ i j, i < j → 2 * |congr U Y i j| ≤ congr U Y i i) ∧
      ∀ m : Fin g → ℝ, c * ∑ i, congr U Y i i * m i ^ 2 ≤ m ⬝ᵥ congr U Y *ᵥ m

def index_one_index_type_constructors_3 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₂₂.map ((↑) : ℤ → ℂ)

def multiplicative_action_instance {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)) * (index_one_index_type_constructors_3 γ τ)⁻¹

def schur_complement_lattice_reduction_congruence {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def symplectic_shift_by_integer : Prop :=
  ∀ (g : ℕ) (k : ℤ), ∃ γ ∈ symplecticGroup (Fin (g + 1)) ℤ,
    ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, multiplicative_action_instance γ τ = τ + Matrix.single 0 0 (k : ℂ)

def witt_vector_is_unit_coeff : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, multiplicative_action_instance γ τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)

def symplectic_schur_complement_action_lattice_reduction_congruence_3 : Prop :=
  ∀ g : ℕ, ∃ γ ∈ symplecticGroup (Fin (g + 1)) ℤ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ,
    (index_one_index_type_constructors_3 γ τ).det = τ 0 0 ∧ (τ 0 0 ≠ 0 → multiplicative_action_instance γ τ = schur_complement_lattice_reduction_congruence τ)

end iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_3
