module
public import Proofs.effective_nullstellensatz_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition

open MvPolynomial _root_.Height

def cramer_rule_determinant : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (b : Fin (r + 1)), wronskian_determinant_effective_nullstellensatz_projective z y ≠ 0 → z b ≠ 0 →
    ∃ (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (wronskian_determinant_effective_nullstellensatz_projective z y I)

def log_derivative_and_kernel_bounds : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : auxiliary_polynomial_data_height_bound_growth_functions ρ)
    (n N₀ a D : ℕ) (τ : Fin D → Fin n → ℤ), N₀ ≤ (s.m + 1) * a → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (if_then_pick : Fin D → (Fin a → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, trivial_square_zero_spec ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ 1) →
      v (evaluation_matrix_sigma_ideal_homogeneous_decomposition τ fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (eval_sigma_entry s z y b₀) (cross_difference_polynomial z y) (if_then_pick k).1 (if_then_pick k).2).det *
          v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
        Λ * product_max_coeff_bound s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D) ∧
      (IsNonarchimedean v →
        v (evaluation_matrix_sigma_ideal_homogeneous_decomposition τ fun k => product_of_evaluations_sigma_ideal_homogeneous_decomposition (eval_sigma_entry s z y b₀) (cross_difference_polynomial z y) (if_then_pick k).1 (if_then_pick k).2).det *
            v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
          product_max_coeff_bound s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D))

def height_sum_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (c : AbsoluteValue F ℝ → ℝ), (∀ v, 1 ≤ c v) →
    (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => c v).Finite →
    ∃ C : ℝ, ∀ (α β γ δ : ℕ) (κ π : Type) [Fintype κ] [Fintype π] (u w : F) (Z : κ → F) (P : π → F), u ≠ 0 →
      w ≠ 0 → (∀ v, (v ∈ AdmissibleAbsValues.archAbsVal (K := F) ∨ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F)) →
        v u ^ α * (⨆ i, v (Z i)) ^ β ≤ c v * v w ^ γ * (⨆ i, v (P i)) ^ δ) →
      β * logHeight Z ≤ δ * logHeight P + C

def admissible_weight_property : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : auxiliary_polynomial_data_height_bound_growth_functions ρ), (∀ v, 1 ≤ product_max_coeff_bound s v) ∧
      (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => product_max_coeff_bound s v).Finite

end bounded_height_framework.effective_nullstellensatz_projective.sigma_ideal_homogeneous_decomposition
