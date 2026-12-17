module
public import Proofs.diophantine_approx_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open MvPolynomial

def defect_sum (r : ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors, ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l

def remaining_log_contribution (S : Finset ℕ) (m : ℤ) : ℝ :=
  ∑ l ∈ m.natAbs.primeFactors \ S, (m.natAbs.factorization l : ℝ) * Real.log l

def sum_logs_of_set (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l

def good_kappa_condition_disjunction (n d : ℕ) (κ : ℝ) : Prop := height_condition_kappa n d κ ∨ (n = 2 ∧ Real.sqrt (2 * d) ≤ κ)

def diophantine_approximation_bound_diophantine_approximation_bounds_3_4 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, IsCoprime x y → eval_two_var F x y ≠ 0 → C * (1 + Real.log (continuity_law_structure F)) ≤ Real.log (max_abs_int_pair x y) →
    ((d : ℝ) - κ - 2 * β) * Real.log (max_abs_int_pair x y) < defect_sum (n - 1) (eval_two_var F x y)

def existence_of_constant_diophantine_approximation_bounds_3_3 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, good_kappa_condition_disjunction n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → diophantine_approximation_bound_diophantine_approximation_bounds_3_4 n d κ β C F

def parametric_constant_bound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, good_kappa_condition_disjunction n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → diophantine_approximation_bound_diophantine_approximation_bounds_3_4 n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def computable_constant_exists_diophantine_approximation_bounds_3_3 : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ parametric_constant_bound fun n d t => C (n, d, t)

def diophantine_bound_with_sieve (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → eval_two_var F x y ≠ 0 →
    C * (1 + Real.log (continuity_law_structure F)) ≤ Real.log (max_abs_int_pair x y) →
      ((d : ℝ) - κ - 2 * β) * Real.log (max_abs_int_pair x y) < remaining_log_contribution S (eval_two_var F x y) + ((n - 1 : ℕ) : ℝ) * sum_logs_of_set S

def existence_of_bound_multivar : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, good_kappa_condition_disjunction n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → diophantine_bound_with_sieve n d κ β C F

def computable_bound_multivar (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, good_kappa_condition_disjunction n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → diophantine_bound_with_sieve n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def computable_existence_multivar : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ computable_bound_multivar fun n d t => C (n, d, t)

def coprime_root_log_bound (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) → ∀ x y : ℤ, IsCoprime x y → eval_two_var F x y ≠ 0 →
    (∀ l : ℕ, l.Prime → l ∣ (eval_two_var F x y).natAbs → l ∈ S) →
      Real.log (max_abs_int_pair x y) < C * (1 + Real.log (continuity_law_structure F)) ∨
        ((d : ℝ) - κ - 2 * β) * Real.log (max_abs_int_pair x y) < ((n - 1 : ℕ) : ℝ) * sum_logs_of_set S

def existence_of_bound_coprime_root : Prop :=
  ∀ n d : ℕ, 2 ≤ n → 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ 1 → ∃ C : ℝ,
    ∀ κ : ℝ, good_kappa_condition_disjunction n d κ → ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → coprime_root_log_bound n d κ β C F

def computable_bound_coprime_root (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, good_kappa_condition_disjunction n d κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → coprime_root_log_bound n d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def computable_existence_coprime_root : Prop := ∃ C : ℕ × ℕ × ℕ → ℕ, Computable C ∧ computable_bound_coprime_root fun n d t => C (n, d, t)

def irrational_root_approximation_bound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y → C * (1 + Real.log (complexification_and_tensor_lift f) + sum_logs_of_set S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) < |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

def existence_of_irrationality_measure : Prop := ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ C : ℝ, irrational_root_approximation_bound d ε C

def computable_irrationality_measure (C : ℕ → ℕ → ℕ) : Prop := ∀ d t : ℕ, 2 ≤ d → irrational_root_approximation_bound d (1 / ((t : ℝ) + 1)) (C d t)

def computable_existence_irrationality_measure : Prop := ∃ C : ℕ × ℕ → ℕ, Computable C ∧ computable_irrationality_measure fun d t => C (d, t)

def abc_radical_bound_diophantine_approximation_bounds_3 (ε C : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → C ≤ Real.log c →
    (c : ℝ) < ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 / (3 - Real.sqrt 6) + ε)

def existence_of_abc_bound : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, abc_radical_bound_diophantine_approximation_bounds_3 ε C

def computable_abc_bound (C : ℕ → ℕ) : Prop := ∀ t : ℕ, abc_radical_bound_diophantine_approximation_bounds_3 (1 / ((t : ℝ) + 1)) (C t)


theorem base_case_n2d3 : good_kappa_condition_disjunction 2 3 (5 / 2) ∧ 2 * (1 / ((19 : ℕ) + 1 : ℝ)) ≤ (3 : ℕ) - (5 / 2 : ℝ) := by
  refine ⟨Or.inr ⟨rfl, ?_⟩, by norm_num⟩
  rw [show (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) by rw [Real.sqrt_sq]; norm_num]
  exact Real.sqrt_le_sqrt (by norm_num)

theorem example_polynomial_evaluation :
    (X 0 * X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      IsCoprime (1 : ℤ) 2 ∧ eval_two_var (X 0 * X 1 * (X 0 + X 1)) 1 2 = 6 := by
  refine ⟨((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).mul
    ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)), isCoprime_one_left, ?_⟩
  norm_num [eval_two_var]

end bounded_height_framework.diophantine_approximation_bounds_2
