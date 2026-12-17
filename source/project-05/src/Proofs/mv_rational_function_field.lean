module
public import Proofs.diophantine_approx_bound_6

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.diophantine_square_bounded_propositions

open diophantine_approximation_height_bounds MvPolynomial

def multivariate_rational_function_field (m : ℕ) : Type := FractionRing (MvPolynomial (Fin m) ℚ)

instance (m : ℕ) : Field (multivariate_rational_function_field m) := inferInstanceAs (Field (FractionRing _))

instance (m : ℕ) : Algebra (MvPolynomial (Fin m) ℚ) (multivariate_rational_function_field m) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance (m : ℕ) : IsFractionRing (MvPolynomial (Fin m) ℚ) (multivariate_rational_function_field m) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance (m : ℕ) : CharZero (multivariate_rational_function_field m) :=
  (RingHom.charZero_iff (IsFractionRing.injective (MvPolynomial (Fin m) ℚ) (multivariate_rational_function_field m))).1
    inferInstance

def variable_tuple (m : ℕ) : Fin (m + 1) → multivariate_rational_function_field m :=
  Fin.cons 1 fun i => algebraMap (MvPolynomial (Fin m) ℚ) (multivariate_rational_function_field m) (X i)

def nonzero_gradient_condition {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ x : Fin n → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i F) = 0) → x = 0

theorem variable_tuple_nonzero (m : ℕ) (b : Fin (m + 1)) : variable_tuple m b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [variable_tuple]
  · simp only [variable_tuple, Fin.cons_succ, ne_eq]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact X_ne_zero i

def construct_pair_from_data (m N : ℕ)
    (shift_deriv : Module.Basis (Fin m) (multivariate_rational_function_field m) (Derivation ℚ (multivariate_rational_function_field m) (multivariate_rational_function_field m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (variable_tuple m)) = ⊤)
    (log_height_div : aeval (variable_tuple m) F ≠ 0) : Pair where
  K := multivariate_rational_function_field m
  M := m
  x := variable_tuple m
  x_zero := rfl
  x_ne := variable_tuple_nonzero m
  adjoin_eq_top_4 := hadj
  n := m
  shift_deriv := shift_deriv
  r := 1
  g := fun _ => F
  deg := fun _ => N
  homogeneous := fun _ => hF
  proper := ⟨0, log_height_div⟩

def ratio_power_over_polynomial (m e : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ) (i : Fin (m + 1)) :
    multivariate_rational_function_field m :=
  variable_tuple m i ^ e / aeval (variable_tuple m) F

def witt_derivation_formula (P : Pair) (b : Fin (P.M + 1)) (G : MvPolynomial (Fin (P.M + 1)) ℤ) : P.base_change_index b :=
  aeval (fun i => (⟨P.x i / P.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : P.base_change_index b)) G

def lower_bound_conjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → nonzero_gradient_condition F →
    ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∃ c > (0 : ℝ), ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → eval x F ≠ 0 → eval x G ≠ 0 →
        c * ((⨆ i, |x i| : ℤ) : ℝ) ^ ((N : ℝ) - n - ε) ≤ (radical_diophantine_approximation_height_bounds (eval x F).natAbs : ℝ)

def vanishing_on_units_conjecture : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → nonzero_gradient_condition F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ x : Fin n → ℤ, Finset.univ.gcd x = 1 → (eval x F = 1 ∨ eval x F = -1) → eval x G = 0

def main_implication_lower_bound : Prop := uniform_linear_growth_bound → lower_bound_conjecture

def main_implication_vanishing_diophantine_square_bounded_propositions : Prop := uniform_linear_growth_bound → vanishing_on_units_conjecture

def dual_basis_existence_diophantine_square_bounded_propositions : Prop :=
  ∀ m : ℕ, ∃ shift_deriv : Module.Basis (Fin m) (multivariate_rational_function_field m)
      (Derivation ℚ (multivariate_rational_function_field m) (multivariate_rational_function_field m)),
    ∀ i j : Fin m, shift_deriv j (variable_tuple m i.succ) = if i = j then 1 else 0

def variable_tuple_generates_field : Prop :=
  ∀ m : ℕ, IntermediateField.adjoin ℚ (Set.range (variable_tuple m)) = ⊤

def nonvanishing_homogeneous_polynomial : Prop :=
  ∀ (m N : ℕ) (F : MvPolynomial (Fin (m + 1)) ℤ), F.IsHomogeneous N → F ≠ 0 →
    aeval (variable_tuple m) F ≠ 0

def determinant_formula_diophantine_square_bounded_propositions : Prop :=
  ∀ (m : ℕ) (shift_deriv : Module.Basis (Fin m) (multivariate_rational_function_field m)
      (Derivation ℚ (multivariate_rational_function_field m) (multivariate_rational_function_field m))),
    (∀ i j : Fin m, shift_deriv j (variable_tuple m i.succ) = if i = j then 1 else 0) → ∀ b : Fin (m + 1),
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        (Matrix.of fun l k => shift_deriv k (variable_tuple m (b.succAbove l) / variable_tuple m b)).det =
          s * (variable_tuple m b)⁻¹ ^ (m + 1)

def jacobian_det_quotient_formula_diophantine_square_bounded_propositions : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (m : ℕ) (D : Fin m → Derivation ℚ K K) (t : Fin m → K)
    (P : Fin m → MvPolynomial (Fin m) ℚ), (∀ i, aeval t (P i) ≠ 0) →
      (Matrix.of fun i k => D k (aeval t (P i)) / aeval t (P i)).det =
        aeval t (Matrix.of fun i l => pderiv l (P i)).det *
          (Matrix.of fun l k => D k (t l)).det / ∏ i, aeval t (P i)

def prime_spectrum_nonvanishing_derivative : Prop :=
  ∀ (m N : ℕ) (shift_deriv : Module.Basis (Fin m) (multivariate_rational_function_field m)
      (Derivation ℚ (multivariate_rational_function_field m) (multivariate_rational_function_field m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (variable_tuple m)) = ⊤)
    (log_height_div : aeval (variable_tuple m) F ≠ 0), nonzero_gradient_condition F →
    ∀ (b : Fin (m + 1)) (q : PrimeSpectrum ((construct_pair_from_data m N shift_deriv F hF hadj log_height_div).base_change_index b)),
      witt_derivation_formula _ b F ∈ q.asIdeal →
        ∃ l : Fin m, witt_derivation_formula _ b (pderiv (b.succAbove l) F) ∉ q.asIdeal

def dual_basis_derivative_property : Prop :=
  ∀ (m N : ℕ) (shift_deriv : Module.Basis (Fin m) (multivariate_rational_function_field m)
      (Derivation ℚ (multivariate_rational_function_field m) (multivariate_rational_function_field m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (variable_tuple m)) = ⊤)
    (log_height_div : aeval (variable_tuple m) F ≠ 0),
    (∀ i j : Fin m, shift_deriv j (variable_tuple m i.succ) = if i = j then 1 else 0) → nonzero_gradient_condition F →
      m + 1 ≤ N → ∀ i : Fin (m + 1),
        (construct_pair_from_data m N shift_deriv F hF hadj log_height_div).decomposition_property 1 0 (ratio_power_over_polynomial m (N - (m + 1)) F i)

def main_chain_implication_diophantine_square_bounded_propositions : Prop :=
  determinant_formula_diophantine_square_bounded_propositions → jacobian_det_quotient_formula_diophantine_square_bounded_propositions → prime_spectrum_nonvanishing_derivative → dual_basis_derivative_property

def subalgebra_homogeneous_polynomial_existence : Prop :=
  ∀ (m : ℕ) (A : Subalgebra ℚ (multivariate_rational_function_field m)), A.FG →
    ∃ (G : MvPolynomial (Fin (m + 1)) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
      ∀ y : Fin (m + 1) → ℤ, eval y G ≠ 0 → y 0 ≠ 0 ∧ ∃ φ : A →ₐ[ℚ] ℚ,
        ∀ (i : Fin m) (h : variable_tuple m i.succ ∈ A), φ ⟨_, h⟩ = (y i.succ : ℚ) / y 0

def log_height_evaluation_identity : Prop :=
  ∀ (m N : ℕ) (shift_deriv : Module.Basis (Fin m) (multivariate_rational_function_field m)
      (Derivation ℚ (multivariate_rational_function_field m) (multivariate_rational_function_field m)))
    (F : MvPolynomial (Fin (m + 1)) ℤ) (hF : F.IsHomogeneous N)
    (hadj : IntermediateField.adjoin ℚ (Set.range (variable_tuple m)) = ⊤)
    (log_height_div : aeval (variable_tuple m) F ≠ 0) (y : Fin (m + 1) → ℤ),
    Finset.univ.gcd y = 1 → y 0 ≠ 0 → eval y F ≠ 0 →
      (construct_pair_from_data m N shift_deriv F hF hadj log_height_div).defect_sum (F := ℚ)
          (fun i => (y i : ℚ) / y 0) = Real.log (radical_diophantine_approximation_height_bounds (eval y F).natAbs)

def log_height_power_scaling : Prop :=
  ∀ (n e : ℕ) (y : Fin (n + 1) → ℤ) (s : ℚ), Finset.univ.gcd y = 1 → y 0 ≠ 0 → s ≠ 0 →
    Height.logHeight (fun i => ((y i : ℚ) / y 0) ^ e * s) = e * Real.log ((⨆ i, |y i| : ℤ) : ℝ)

def second_main_chain_implication : Prop :=
  uniform_linear_growth_bound → dual_basis_existence_diophantine_square_bounded_propositions → variable_tuple_generates_field → nonvanishing_homogeneous_polynomial →
    dual_basis_derivative_property → subalgebra_homogeneous_polynomial_existence → log_height_evaluation_identity → log_height_power_scaling →
      lower_bound_conjecture

def lower_bound_implies_vanishing_on_units : Prop := lower_bound_conjecture → vanishing_on_units_conjecture

end valuation_height_bounds_4.diophantine_square_bounded_propositions
