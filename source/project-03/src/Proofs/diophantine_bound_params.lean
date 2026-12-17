module
public import Proofs.bounded_height_covering
public import Proofs.weighted_poly_approximation_2
public import Proofs.cubic_approx_bound

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

def delta_n_linear_bound (δ n : ℕ) : ℕ := (3 * δ + 4) * (n + 1)
def delta_n_eighth_power (δ n : ℕ) : ℕ := (δ + delta_n_linear_bound δ n + 2) ^ 8
def b_bound_plus_one (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (delta_n_eighth_power δ n) + 1
def b_bound_plus_one_alt (B : ℕ → ℕ) (_a _b δ n : ℕ) : ℕ := B (delta_n_eighth_power δ n) + 1
def c0_bound (C0 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C0 1 1 d n + 4 * d * (n + 1) + 4
def c1_bound (C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := C1 1 1 d n + 4 * (d + 1) * (n + 1)
def exponential_bound_diophantine_approximation_bounds_3 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ (C0 2 3 6 n + 2 * C1 2 3 6 n)

end bounded_height_framework.diophantine_approximation_bounds_2

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def phi_polynomial_shift (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

def constant_times_variable (i : Fin 2) (σ : ℤ) : ℕ → Unit → MvPolynomial (Fin 3) ℤ := fun _ _ => C σ * X (Fin.castSucc i)

def evaluation_triple (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, eval_two_var Φ x y]

def auxiliary_nonvanishing_condition_diophantine_approximation_bounds_3 (p : ℕ) [Fact p.Prime] (k K : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) (i : Fin 2) (σ x y : ℤ)
    (τ : Fin 3 → ℝ) (γ : ℝ) : Prop :=
  ∃ F ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k (fun j => aeval (teichm_ller_lift p (fun _ : Fin 3 => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (phi_polynomial_shift Φ j)) τ
      (fun _ => γ) (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (constant_times_variable i σ j f)) ^ K) 1,
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin 3 => 2) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (evaluation_triple Φ x y)) F ≠ 0

def main_hypothesis_diophantine_approximation_bounds_3 (a b δ k K : ℕ) (e μ : ℝ) : Prop :=
  ∀ Φ : MvPolynomial (Fin 2) ℤ, matrix_step_function_data_structure a b δ Φ → ∃ D : ℤ, D ≠ 0 ∧ negation_vector D ≤ k * (1 + Real.log (continuity_law_structure Φ)) ∧
    ∀ (i : Fin 2) (σ x y : ℤ), (σ = 1 ∨ σ = -1) → x ≠ 0 → y ≠ 0 → eval_two_var Φ x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * eval_two_var Φ x y * D →
    ∀ (s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ a * s → 0 ≤ τ 1 → τ 1 ≤ b * s → 0 ≤ τ 2 →
      τ 2 ≤ δ * s → auxiliary_nonvanishing_condition_diophantine_approximation_bounds_3 p k K Φ i σ x y τ (s * ((wt a b i : ℝ) * K + e) - (s * δ - τ 2) * μ)

def parameter_constraints_diophantine_approximation_bounds_3_2 (a b δ n k K : ℕ) (e μ : ℝ) : Prop :=
  3 ≤ k ∧ δ ≤ k ∧ K ≤ k ∧ 0 < μ ∧ (δ : ℝ) * μ ≤ a * K + e ∧
    e + 4 * ((max δ b : ℕ) : ℝ) / k ≤ μ * (threshold_value_diophantine_approximation_bounds_3 a b δ + 1 / ((n : ℝ) + 1))

def parameter_existence_diophantine_approximation_bounds_3 : Prop :=
  ∀ a b δ n : ℕ, 0 < a → a ≤ b → a + b < δ → 1 / ((n : ℝ) + 1) ≤ δ - threshold_value_diophantine_approximation_bounds_3 a b δ →
    ∃ (K : ℕ) (e μ : ℝ), parameter_constraints_diophantine_approximation_bounds_3_2 a b δ n (delta_n_eighth_power δ n) K e μ ∧ main_hypothesis_diophantine_approximation_bounds_3 a b δ (delta_n_eighth_power δ n) K e μ

def main_implication_diophantine_approximation_bounds_3 : Prop :=
  ∀ (a b δ n k K J₀ Q : ℕ) (e μ : ℝ), 0 < a → a ≤ b → a + b < δ → parameter_constraints_diophantine_approximation_bounds_3_2 a b δ n k K e μ →
    main_hypothesis_diophantine_approximation_bounds_3 a b δ k K e μ → witt_vector_submodule_bounds (Fin 3) Unit Unit 2 1 k J₀ Q →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, matrix_step_function_data_structure a b δ Φ → height_bounded_by a b δ (1 / ((n : ℝ) + 1)) (J₀ + 1) (Q + 1) Φ

def implication_chain_1_diophantine_approximation_bounds_3 : Prop := main_conjecture_diophantine_approximation_bounds_3_3 → exists_homogeneous_squarefree_bound
def implication_chain_2_diophantine_approximation_bounds_3 : Prop := exists_homogeneous_squarefree_bound → exists_irreducible_univariate_bound
def implication_chain_3_diophantine_approximation_bounds_3 : Prop := main_conjecture_diophantine_approximation_bounds_3_3 → exists_cubic_thue_morse_bound
def beta_condition_implies_two_properties : Prop :=
  ∀ β schwarz_form_and_metric_smoothness : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → discriminant_bound_property_diophantine_approximation_bounds_3 β schwarz_form_and_metric_smoothness → root_approximation_property_diophantine_approximation_bounds_3 β schwarz_form_and_metric_smoothness ∧ mahler_measure_approximation_bound β schwarz_form_and_metric_smoothness
def coefficient_function_existence_1 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, computable_bivariate_diophantine_bound_with_params C0 C1 → joint_diophantine_bound_with_params (c0_bound C0) (c1_bound C1)
def coefficient_function_existence_2 : Prop := ∀ C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ, computable_bivariate_diophantine_bound_with_params C0 C1 → computable_cubic_thue_morse_bound (exponential_bound_diophantine_approximation_bounds_3 C0 C1)

end bounded_height_framework.diophantine_approximation_bounds_2
