module
public import Proofs.weighted_poly_approximation_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

def binomial_tail_sum_diophantine_approximation_bounds_3 (n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ((2 * n - 1).choose (n + i) : ℝ) * s ^ (n + i) * (1 - s) ^ (n - 1 - i)

def height_condition_kappa (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * binomial_tail_sum_diophantine_approximation_bounds_3 n (1 / κ) ≤ 1

def max_abs_int_pair (x y : ℤ) : ℝ := max |(x : ℝ)| |(y : ℝ)|

def height_bound_framework (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)

def height_inequality_condition (d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → eval_two_var F x y ≠ 0 → C * (1 + Real.log (continuity_law_structure F)) ≤ Real.log (max_abs_int_pair x y) →
    ((d : ℝ) - κ - β) * Real.log (max_abs_int_pair x y) < Real.log |(eval_two_var F x y : ℝ)|

def existence_of_constant_diophantine_approximation_bounds_3_2 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, height_condition_kappa n d κ → β ≤ d - κ → ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → height_inequality_condition d κ β C F

def computable_constant_property (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, height_condition_kappa n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → height_inequality_condition d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def computable_constant_exists_diophantine_approximation_bounds_3_2 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ computable_constant_property fun n d t => C (n, d, t)

def height_condition_kappa_alt (n d : ℕ) (κ : ℝ) : Prop := 2 ≤ κ ∧ (d : ℝ) * (4 * (κ - 1)) ^ n ≤ κ ^ (2 * n)

def computable_constant_property_alt (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, height_condition_kappa_alt n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → height_inequality_condition d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def diophantine_approximation_bound_diophantine_approximation_bounds_3_2 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C * (1 + Real.log (complexification_and_tensor_lift f)) ≤ Real.log y →
      (y : ℝ) ^ (-2 - ε) < |α - x / y|

def roth_theorem_statement : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, diophantine_approximation_bound_diophantine_approximation_bounds_3_2 d ε C

def effective_roth_bound (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → diophantine_approximation_bound_diophantine_approximation_bounds_3_2 d (1 / ((t : ℝ) + 1)) (C d t)

def computable_roth_constants : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ effective_roth_bound fun d t => C (d, t)

theorem example_roth_constants_d2 : height_condition_kappa 2 3 (11 / 4) ∧ 1 / ((4 : ℕ) + 1 : ℝ) ≤ (3 : ℕ) - (11 / 4 : ℝ) := by
  refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩
  simp [binomial_tail_sum_diophantine_approximation_bounds_3, Finset.sum_range_succ, Nat.choose]
  norm_num

theorem example_roth_constants_d15 : height_condition_kappa_alt 15 3 (11 / 4) := by
  refine ⟨by norm_num, ?_⟩
  norm_num

theorem homogeneous_coprime_evaluation :
    (X 0 ^ 3 - C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (5 : ℤ) 4 ∧ eval_two_var (X 0 ^ 3 - C 2 * X 1 ^ 3) 5 4 = -3 := by
  have h2 : (C 2 * X 1 ^ 3 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 := by
    simpa using (isHomogeneous_C (Fin 2) (2 : ℤ)).mul (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 3)
  refine ⟨(isHomogeneous_X_pow _ _).sub h2, ?_, ?_⟩
  · exact ⟨1, -1, by norm_num⟩
  · norm_num [eval_two_var]

end bounded_height_framework.diophantine_approximation_bounds_2
