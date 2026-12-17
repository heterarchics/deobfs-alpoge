import Proofs.nullstellensatz_height_lift
import Proofs.hensel_lift_height_bound

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V MvPolynomial _root_.diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.hensel_lift_transcendence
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

def size_parameter_class (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, main_estimates_and_descent g (𝓛.R i)) ∧ ∀ i, main_estimates_and_descent g (𝓛.ρ i)

def height_sum_solution_point_auxiliary_data : ℝ := 1 + ∑ k, ht (𝓛.c k)

def tangent_condition (x v : σ ⊕ Fin r → ℚ) : Prop :=
  ∀ i, ∑ l, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous 𝓛.c x (pderiv (.inr l) (𝓛.ρ i)) * v l = 0

structure good_point_structure_auxiliary_data_good_points (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) :
    Prop where
  ne_zero : ∀ l, x l ≠ 0
  zero : ∀ i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous 𝓛.c x (𝓛.ρ i) = 0
  h_det_ne_zero_2 : aeval x (jacobian_matrix_outside_set fun i => height_bound_framework_3.recursive_height_bound_chain.subst 𝓛.c (𝓛.ρ i)) ≠ 0
  etale : jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map 𝓛.e)
      (fun i => height_bound_framework_3.recursive_height_bound_chain.subst 𝓛.c (𝓛.R i)) (x ∘ .inl)
  dual : ∀ i j, V i (.inl j) = if i = j then 1 else 0
  tangent : ∀ i, 𝓛.tangent_condition x (V i)
  rational_independence_exponentiation : ∀ i j, A i (.inl (𝓛.e j)) = if i = j then 1 else 0
  shift_le_x : ∀ k, 𝓛.tangent_condition x (A k) ∧
    ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous 𝓛.c (x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * A k
        (.inl l) = 0

def sub_equiv_mapped_inductive {r' : ℕ} (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
    (Λ : ℝ) : Prop :=
  (∀ b, 𝓛.tangent_condition x (ν b)) ∧ (∀ z : σ → ℚ, ∃ y y', ∀ i, z i =
    (Matrix.vecMul y A + Matrix.vecMul y' ν) (.inl i)) ∧ ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧
      Real.log (m₀ * m₁) ≤ Λ ∧ ∀ w, ∃ B : Fin 𝓛.s → σ ⊕ Fin r, (A.submatrix id B).det ≠ 0 ∧ ∀ b y,
        (∀ j, (ν b + Matrix.vecMul y A) (B j) = 0) → ∀ l,
            seminorm_approximation_pairings.weighted_norm_adelic_transcendence_setup w (m₀ * ((ν b + Matrix.vecMul y A) l / x l)) ≤ w.elim (m₀ * m₁ : ℝ)
                fun _ => 1

def existence_of_auxiliary_data_auxiliary_data_good_points (x : σ ⊕ Fin r → ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (g : ℕ)
    (Λ : ℝ) : Prop :=
  ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → ℚ) (r' : ℕ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ),
    card γ' ≤ g ∧ (∀ k, ht (c' k) ≤ Λ) ∧ r' ≤ card σ ∧
        (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) ∧ 𝓛.sub_equiv_mapped_inductive x A ν Λ
end system_data

variable (a : ℕ) (G : ℕ → ℕ)

def main_height_bound_statement_witt_vector_approximation_2 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : system_data σ r)
    (K k δ l y g Q : ℕ)
  (x : σ ⊕ Fin r → ℚ) V A (J Λ : ℝ), 0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, (height_bound_framework_3.recursive_height_bound_chain.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) → (K + 1) * (2 * l + δ + 10
      * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → 𝓛.size_parameter_class g → 𝓛.good_point_structure_auxiliary_data_good_points x V A →
      𝓛.existence_of_auxiliary_data_auxiliary_data_good_points x A g Λ →
  (Q + 2) ^ G g * (𝓛.height_sum_solution_point_auxiliary_data + Λ) ≤ J → ∑ l, Height.logHeight₁ (x l) ≤ K * J →
    auxiliary_bound_property_hensel_lift_transcendence x V (J / k) → small_height_root_exists (G g) (J / (Q + 1)) fun i => x (.inl (𝓛.e i))

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
