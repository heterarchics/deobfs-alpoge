module
public import Proofs.height_lower_bound_framework
public import Auxiliary.weight_bounded_filtration
public import Proofs.frobenius_lift_filtration

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def companion_matrix_2x2 {A : Type} [CommRing A] (θ : A) : Matrix (Fin 2) (Fin 2) A := !![0, 1; 1, θ]

def matrix_witt_vector_existence_property (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P, valuation_weight_filtration.bounded_pole_structure B' m (l * T) ((l + c) * T) T P

def nonzero_polynomial_existence_property (q s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r T : ℕ),
    r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ intersection_submodule_height_bound_framework_4 p K m θ r l T s

def auxiliary_homogeneous_polynomial_existence (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : computable_with_exp_bound K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weight_eq_submodule p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ map_stab p dep K h ∈ ideal_from_degree_bound p (2 * S) Q

def offset_q_plus_four (q : ℕ) : ℕ := q + 4

def linear_expr_3q_plus_16 (q : ℕ) : ℕ := 3 * q + 16

def composite_expr_plus_2linear (q : ℕ) : ℕ := offset_q_plus_four q + 1 + 2 * linear_expr_3q_plus_16 q

def shifted_composite_expr (q : ℕ) : ℕ := composite_expr_plus_2linear q + 3

def half_power_of_two (q l : ℕ) : ℕ := 4 ^ ((l + offset_q_plus_four q + 1) / 2) - 1

def bound_l (q l : ℕ) : ℕ :=
  (fun N : ℕ => (N + 1) * N)^[2 * half_power_of_two q l] (2 * (8 * (half_power_of_two q l + 1) ^ 2 * (l + (composite_expr_plus_2linear q + 2))))

end bounded_height_framework.height_bound_framework.witt_approximation_core
