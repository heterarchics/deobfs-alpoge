module
public import Proofs.smallness_dual_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.is_data_bundle.matrix_factorization
open Matrix bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_roth_theorem
open Fintype (card)

def nonsingular_submatrix_properties : Prop := ∀ (F ι β : Type) [Field F] [Fintype ι] [Fintype β] [DecidableEq ι]
  [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F), A.rank = card β →
    ∃ (e : β ↪ ι) (Λ : Matrix ι β F), (A.submatrix e id).det ≠ 0 ∧ A = Λ * A.submatrix e id ∧
      ∀ i j, w (Λ i j) ≤ 1

def determinant_factorization_for_rank_deficient : Prop := ∀ (F μ β : Type) [Field F] [Fintype μ] [Fintype β] [DecidableEq μ]
  [DecidableEq β], (∀ (A : Matrix (μ ⊕ β) μ F) (B : Matrix (μ ⊕ β) β F), B.rank < card β →
    (fromCols A B).det = 0) ∧
  ∀ (A : Matrix (μ ⊕ β) μ F) (B Λ : Matrix (μ ⊕ β) β F) (e : β ↪ μ ⊕ β)
    (σ : μ ≃ {i // i ∉ Set.range e}), B = Λ * B.submatrix e id →
    ∃ s : F, s ^ 2 = 1 ∧ (fromCols A B).det =
      s * (B.submatrix e id).det * ((A - Λ * A.submatrix e id).submatrix (fun k ↦ (σ k).1) id).det

def bounded_linear_combination_matrix_factorization : Prop := ∀ (ι β : Type) [Fintype β] (w : Option Nat.Primes) (x u : ι → ℚ)
  (v : β → ι → ℚ) (c : β → ℚ), witt_coefficient_filter_condition w 1 x u → (∀ j, witt_coefficient_filter_condition w 1 x (v j)) →
    (∀ j, weighted_norm_adelic_transcendence_setup w (c j) ≤ 1) →
      witt_coefficient_filter_condition w 1 x (w.elim ((card β + 1 : ℚ)⁻¹) (fun _ ↦ 1) • (u - ∑ j, c j • v j))

def determinant_bound_composition : Prop := ∀ (ι κ μ β : Type) [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ]
  [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ)
  (w : Option Nat.Primes) (b₁ b₂ : ℝ),
  (∀ (C' : Matrix β (κ ⊕ μ) ℚ) (C : Matrix β β ℚ),
    (∀ a, witt_coefficient_filter_condition w 1 x ((C' * fromRows V W + C * U) a)) → weighted_norm_adelic_transcendence_setup w C.det ≤ b₁) →
  (∀ (C' : Matrix μ κ ℚ) (C : Matrix μ μ ℚ),
    (∀ a, witt_coefficient_filter_condition w 1 x ((C' * V + C * W) a)) → weighted_norm_adelic_transcendence_setup w C.det ≤ b₂) →
  ∀ (C' : Matrix (μ ⊕ β) κ ℚ) (C : Matrix (μ ⊕ β) (μ ⊕ β) ℚ),
    (∀ a, witt_coefficient_filter_condition w 1 x ((C' * V + C * fromRows W U) a)) →
      weighted_norm_adelic_transcendence_setup w C.det ≤ w.elim ((card β + 1 : ℝ) ^ card μ) (fun _ ↦ 1) * b₁ * b₂

def main_theorem_dependency_chain_matrix_factorization : Prop := modular_forms_eisenstein_galois.main_hypotheses_bundle_main_approximation_theorem → nonsingular_submatrix_properties → determinant_factorization_for_rank_deficient → bounded_linear_combination_matrix_factorization → determinant_bound_composition

end bounded_height_framework.V.height_bound_roth_theorem.is_data_bundle.matrix_factorization
