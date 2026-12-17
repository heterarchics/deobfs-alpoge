module
public import Proofs.hilbert_nullstellensatz_extension
public import Proofs.hensel_lift_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.V.adelic_transcendence_setup (weighted_norm_adelic_transcendence_setup)
open Fintype (card)

structure system_data (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] system_data.fintype

namespace system_data
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : system_data σ r)

def size_bound_class (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, main_estimates_and_descent g (𝓛.R i)) ∧ ∀ i, main_estimates_and_descent g (𝓛.ρ i)

def bounded_level_bound : ℝ := 1 + ∑ k, ht (𝓛.c k)

def tangent_direction_condition (x v : σ ⊕ Fin r → ℚ) : Prop := ∀ i, ∑ l, eval_at_derivation 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure solution_point_data (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) : Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, eval_at_derivation 𝓛.c x (𝓛.ρ i) = 0
  h_det_ne_zero_13 : aeval x (det_ratio_def fun i => subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map 𝓛.e) (fun i => subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.tangent_direction_condition x (V i)
  rational_independence_exponentiation : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  shift_le_x : ∀ k, 𝓛.tangent_direction_condition x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, eval_at_derivation 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k (.inl l) = 0

def sub_equiv_mapped_inductive {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.tangent_direction_condition x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i = (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧
    ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧ Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r,
      (A.submatrix id B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) →
        ∀ l, weighted_norm_adelic_transcendence_setup w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ) fun _ => 1

def existence_of_auxiliary_data_solution_point_auxiliary_data (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ) (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ), card γ' ≤ g ∧
    (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧ (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) ∧ 𝓛.sub_equiv_mapped_inductive x A ν Λ
end system_data

variable (a : ℕ) (G : ℕ → ℕ)

def main_estimate_number_field_approximation_and_witt_vectors : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : system_data σ r) (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.size_bound_class g → 𝓛.solution_point_data x V A → 𝓛.existence_of_auxiliary_data_solution_point_auxiliary_data x A g Λ →
  (Q + 2) ^ G g * (𝓛.bounded_level_bound + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J → green_function_bound x V (J / k) →
    height_bound_exists_diophantine_approximation_framework_2 (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

def iterate_growth_bounds_3 (Y : ℕ → ℕ) : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : system_data σ r) (g : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A, (card σ + r + 1) ^ (card σ + 1) ≤ a → (∀ i, ∃ f, 𝓛.ρ i = rename .inr f) → 𝓛.size_bound_class g →
  𝓛.solution_point_data x V A → has_small_degree_annihilator (Y g) (x ∘ .inl) ∨ (height_bound_exists_diophantine_approximation_framework_2 (G g) (Y g * 𝓛.bounded_level_bound) fun i => x (.inl (𝓛.e i))) ∨
    𝓛.existence_of_auxiliary_data_solution_point_auxiliary_data x A (G g) (Y g * 𝓛.bounded_level_bound)

end bounded_height_framework.V.four_distinct_indices
