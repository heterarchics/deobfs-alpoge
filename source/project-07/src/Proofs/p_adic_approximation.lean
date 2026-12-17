import Proofs.tower_exp_approximation
import Proofs.assignment_weight_existence

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.diophantine_approximation_main_5
open entropy_decomposition_determinant MvPolynomial hilbert_nullstellensatz_core

section exponential_weight_set
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}
open Classical in
def eval_integer_coefficient (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ) (pl : ℕ → φ → ι) :
    message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => evaluate_y_over_D (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def eval_exponent_function (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) : message_type ι s (block_count_from_fintype ι n s k) → diagram_energy_bounds ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end exponential_weight_set

def tau_upper_bound_ideal_membership_bounds : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : configuration_type_transcendence_size_parameter_2 ι φ s k), 1 ≤ k →
  ∀ l, (main_structure_instance_transcendence_size_parameter ι κ φ n s k x).τ l ≤ 1

def main_approximation_implication_ideal_membership_bounds : Prop := polynomial_evaluation_bound_hilbert_nullstellensatz_core → parameter_growth_conditions → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : configuration_type_transcendence_size_parameter_2 ι φ s k),
    (((Q + 1) * tower_height k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ negation_vector (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * tower_height k : ℕ) : ℝ) * (negation_vector (y l) - e l * Real.log q) ≤ J) →
    (∀ i, height_bound_algebraic_independence k ((Q + 1) * tower_height k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → valid_assignment_conditions x g τ γ →
    admissible_data_approximation_framework_2 (main_structure_instance_transcendence_size_parameter ι κ φ n s k x) Q J q (eval_integer_coefficient (s := s) (k := k) n y w ρ pl) (eval_exponent_function (s := s) (k := k) n e pl)

def p_adic_approximation_property_witt_vector_weight_filtration : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (pl : ℕ → φ → ι)
  (w : ℕ → φ → ℤ) (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (q p : ℕ) (z : ι → ℤ), p.Prime → ¬ (p : ℤ) ∣ q →
  (∀ i, aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) → (∀ j < s, ∀ f, y (pl j f) = w j f) →
  congruence_modulus_condition q ((p : ℤ) ^ n) y e z →
  (∀ v, congruence_modulus_condition q ((p : ℤ) ^ n) (eval_integer_coefficient (s := s) (k := k) n y w ρ pl v) (eval_exponent_function (s := s) (k := k) n e pl v)
      (evaluate_y_over_D (s := s) (k := k) n z ρ (fun j f => X (pl j f)) v)) ∧
    ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)

end bounded_height_framework.E.diophantine_approximation_main_5
