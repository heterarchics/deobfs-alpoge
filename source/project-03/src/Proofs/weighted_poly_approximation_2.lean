module
public import Mathlib

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]

def eval_two_var (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ

def continuity_law_structure (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|

def weighted_max_norm (a b : ℕ) (x y : ℤ) : ℝ := max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))

def threshold_value_diophantine_approximation_bounds_3 (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))

structure matrix_step_function_data_structure (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  frobenius_composition : Nat.Coprime a b
  sigma_tendsto_at_top : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  nonsingular_derivative_elliptic : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  p_prime_in_ring : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)

def height_bounded_by (a b δ : ℕ) (β C0 C1 : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, eval_two_var Φ x y ≠ 0 → C0 + C1 * Real.log (continuity_law_structure Φ) ≤ Real.log (weighted_max_norm a b x y) →
    weighted_max_norm a b x y ^ ((δ : ℝ) - threshold_value_diophantine_approximation_bounds_3 a b δ - β) < |(eval_two_var Φ x y : ℝ)|

def main_conjecture_diophantine_approximation_bounds_3_3 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - threshold_value_diophantine_approximation_bounds_3 a b δ →
    ∃ C0 C1 : ℝ, ∀ Φ : MvPolynomial (Fin 2) ℤ, matrix_step_function_data_structure a b δ Φ → height_bounded_by a b δ β C0 C1 Φ

def main_conjecture_single_constant : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - threshold_value_diophantine_approximation_bounds_3 a b δ →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, matrix_step_function_data_structure a b δ Φ → ∃ C0 : ℝ, height_bounded_by a b δ β C0 0 Φ

def exists_computable_bivariate_diophantine_bound : Prop :=
  ∃ C0 C1 : ℕ × ℕ × ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - threshold_value_diophantine_approximation_bounds_3 a b δ →
      ∀ Φ : MvPolynomial (Fin 2) ℤ, matrix_step_function_data_structure a b δ Φ →
        height_bounded_by a b δ (1 / ((n : ℝ) + 1)) (C0 (a, b, δ, n)) (C1 (a, b, δ, n)) Φ

def computable_bivariate_diophantine_bound_with_params (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - threshold_value_diophantine_approximation_bounds_3 a b δ → ∀ Φ : MvPolynomial (Fin 2) ℤ, matrix_step_function_data_structure a b δ Φ →
    height_bounded_by a b δ (1 / ((n : ℝ) + 1)) (C0 a b δ n) (C1 a b δ n) Φ

def homogeneous_squarefree_value_lower_bound (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, eval_two_var F x y ≠ 0 → C0 + C1 * Real.log (continuity_law_structure F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(eval_two_var F x y : ℝ)|

def exists_homogeneous_squarefree_bound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, homogeneous_squarefree_value_lower_bound d β C0 C1

def complexification_and_tensor_lift (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

def irreducible_univariate_root_rational_approx_bound (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (complexification_and_tensor_lift f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|

def exists_irreducible_univariate_bound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, irreducible_univariate_root_rational_approx_bound d β C0 C1

def exists_computable_joint_diophantine_bound : Prop :=
  ∃ C0 C1 : ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
      homogeneous_squarefree_value_lower_bound d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n)) ∧
      irreducible_univariate_root_rational_approx_bound d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n))

def joint_diophantine_bound_with_params (C0 C1 : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
    homogeneous_squarefree_value_lower_bound d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n) ∧ irreducible_univariate_root_rational_approx_bound d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n)

def cubic_thue_morse_lower_bound (β schwarz_form_and_metric_smoothness : ℝ) : Prop :=
  ∀ x y : ℤ,
    (x ^ 3 ≠ y ^ 2 → schwarz_form_and_metric_smoothness ≤ weighted_max_norm 2 3 x y → weighted_max_norm 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|) ∧
    (4 * x ^ 3 ≠ y ^ 2 → schwarz_form_and_metric_smoothness ≤ weighted_max_norm 2 3 x y →
      weighted_max_norm 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((4 * x ^ 3 - y ^ 2 : ℤ) : ℝ)|)

def exists_cubic_thue_morse_bound : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ schwarz_form_and_metric_smoothness : ℝ, cubic_thue_morse_lower_bound β schwarz_form_and_metric_smoothness

def computable_cubic_thue_morse_bound (schwarz_form_and_metric_smoothness : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → cubic_thue_morse_lower_bound (1 / ((n : ℝ) + 1)) (schwarz_form_and_metric_smoothness n)

def binary_cubic_form (c : Fin 4 → ℤ) (x y : ℤ) : ℤ := c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3

def binary_cubic_discriminant (c : Fin 4 → ℤ) : ℤ :=
  c 1 ^ 2 * c 2 ^ 2 - 4 * c 0 * c 2 ^ 3 - 4 * c 1 ^ 3 * c 3 - 27 * c 0 ^ 2 * c 3 ^ 2 + 18 * c 0 * c 1 * c 2 * c 3

def binary_cubic_hessian (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (c 1 ^ 2 - 3 * c 0 * c 2) * x ^ 2 + (c 1 * c 2 - 9 * c 0 * c 3) * x * y + (c 2 ^ 2 - 3 * c 1 * c 3) * y ^ 2

def binary_cubic_jacobian (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (27 * c 0 ^ 2 * c 3 - 9 * c 0 * c 1 * c 2 + 2 * c 1 ^ 3) * x ^ 3
  + (27 * c 0 * c 1 * c 3 - 18 * c 0 * c 2 ^ 2 + 3 * c 1 ^ 2 * c 2) * x ^ 2 * y
  + (-27 * c 0 * c 2 * c 3 + 18 * c 1 ^ 2 * c 3 - 3 * c 1 * c 2 ^ 2) * x * y ^ 2
  + (-27 * c 0 * c 3 ^ 2 + 9 * c 1 * c 2 * c 3 - 2 * c 2 ^ 3) * y ^ 3

theorem binary_cubic_covariant_identity (c : Fin 4 → ℤ) (x y : ℤ) :
    4 * binary_cubic_hessian c x y ^ 3 - binary_cubic_jacobian c x y ^ 2 = 27 * binary_cubic_discriminant c * binary_cubic_form c x y ^ 2 := by
  unfold binary_cubic_hessian binary_cubic_jacobian binary_cubic_discriminant binary_cubic_form; ring

def beta_shift (β : ℝ) : ℝ := Real.sqrt (15 / 2) + β / 2

def discriminant_bound_property_diophantine_approximation_bounds_3 (β schwarz_form_and_metric_smoothness : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x y : ℤ), binary_cubic_discriminant c ≠ 0 → binary_cubic_form c x y ≠ 0 → schwarz_form_and_metric_smoothness ≤ weighted_max_norm 2 3 (binary_cubic_hessian c x y) (binary_cubic_jacobian c x y) →
    weighted_max_norm 2 3 (binary_cubic_hessian c x y) (binary_cubic_jacobian c x y) ^ (6 - 2 * beta_shift β) < 27 * |(binary_cubic_discriminant c : ℝ)| * (binary_cubic_form c x y : ℝ) ^ 2

def discriminant_bound_exists : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ schwarz_form_and_metric_smoothness : ℝ, discriminant_bound_property_diophantine_approximation_bounds_3 β schwarz_form_and_metric_smoothness

def max_coefficient_norm (c : Fin 4 → ℤ) : ℝ := max (max |(c 0 : ℝ)| |(c 1 : ℝ)|) (max |(c 2 : ℝ)| |(c 3 : ℝ)|)

def root_approximation_property_diophantine_approximation_bounds_3 (β schwarz_form_and_metric_smoothness : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → binary_cubic_form c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y → 30 * max_coefficient_norm c * max 1 schwarz_form_and_metric_smoothness ≤ y →
      (2 * max_coefficient_norm c * y) ^ (-beta_shift β) / 150 < |α - x / y|

def root_approximation_exists : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ schwarz_form_and_metric_smoothness : ℝ, root_approximation_property_diophantine_approximation_bounds_3 β schwarz_form_and_metric_smoothness

def uniform_dual_height_bound (schwarz_form_and_metric_smoothness : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 →
    discriminant_bound_property_diophantine_approximation_bounds_3 (1 / ((n : ℝ) + 1)) (schwarz_form_and_metric_smoothness n) ∧ root_approximation_property_diophantine_approximation_bounds_3 (1 / ((n : ℝ) + 1)) (schwarz_form_and_metric_smoothness n)

def main_conjunction_of_seven_results : Prop := main_conjecture_diophantine_approximation_bounds_3_3 ∧ main_conjecture_single_constant ∧ exists_homogeneous_squarefree_bound ∧ exists_irreducible_univariate_bound ∧ exists_cubic_thue_morse_bound ∧ discriminant_bound_exists ∧ root_approximation_exists
def auxiliary_conjunction_of_computable_bounds : Prop := exists_computable_bivariate_diophantine_bound ∧ exists_computable_joint_diophantine_bound

end bounded_height_framework.diophantine_approximation_bounds_2
