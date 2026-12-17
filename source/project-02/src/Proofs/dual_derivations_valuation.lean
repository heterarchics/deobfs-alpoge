module
public import Proofs.geometric_height_statements

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

abbrev ring (z : Fin n → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range z)

def dual_derivations_lift_preservation_main_theorems (D : Fin n → Derivation ℚ K K) (z : Fin n → K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0

def uniformly_small_element (h : ℕ) (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop :=
  rationals_and_elements_in_valuation_subring O z ∧ O.valuation (z i) < 1 ∧
    ∀ c : MvPolynomial (Fin n) ℤ, bounded_height_number_field_structure h c → ¬ X i ∣ c → O.valuation (aeval z c) = 1

def uniformly_small_element_all (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop := ∀ h, uniformly_small_element h O z i

def eval_poly_at_point_lift_preservation_main_theorems (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : K := W.eval₂ (aeval z).toRingHom y

def monic_root_nondeg_deriv (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : Prop :=
  W.Monic ∧ eval_poly_at_point_lift_preservation_main_theorems z y W = 0 ∧ eval_poly_at_point_lift_preservation_main_theorems z y W.derivative ≠ 0 ∧ (gen fun o : Option (Fin n) => o.elim y z) = ⊤

def has_rational_expansion (g : ℕ) (z : Fin n → K) : Prop := AlgebraicIndependent ℚ z ∧ n ≤ g ∧
  ∃ s ≤ g, ∃ w : Fin s → K, (∀ l, bounded_dependence_with_constant g z (w l)) ∧ gen w = ⊤

def compatible_valuation_subring_lift_preservation_main_theorems (g : ℕ) (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (O O' : ValuationSubring K) : Prop :=
  n_residue_valuation_subring ℚ n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, bounded_dependence_with_constant g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def approximation_condition_weighted_triple_approximation : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  (∀ g, has_rational_expansion g z → IsTranscendenceBasis ℚ z) ∧ (IsTranscendenceBasis ℚ z → ∀ x, ∃ h, bounded_dependence_with_constant h z x)

def valuation_polynomial_factorization_lift_preservation_main_theorems : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), rationals_and_elements_in_valuation_subring O z → c ≠ 0 → bounded_height_number_field_structure h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), bounded_height_number_field_structure (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def integral_criterion_valuation : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → uniformly_small_element h O z i → bounded_dependence_with_constant h z a → a ∈ O →
    ∃ b, IsIntegral (ring z) b ∧ IsIntegral (ring z) (b * a) ∧ O.valuation b = 1

def l_function_analytic : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → uniformly_small_element h O z i → bounded_dependence_with_constant h z a → a ≠ 0 →
    (a ∈ O → z i ^ h / a ∈ O) ∧
      (O.valuation a < 1 → ∃ e c : ℕ, 0 < e ∧ 0 < c ∧ O.valuation a ^ e = O.valuation (z i) ^ c)

def ramification_height : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K) (i : Fin n),
  AlgebraicIndependent ℚ z → rationals_and_elements_in_valuation_subring O z → O.valuation (z i) < 1 → ∃ O' : ValuationSubring K, uniformly_small_element_all O' z i ∧
    ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1

def rational_scaling_and_valuation : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → uniformly_small_element_all O z i → n_residue_valuation_subring ℚ n O

def derivation_valuation_transfer_lift_preservation_main_theorems : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → dual_derivations_lift_preservation_main_theorems D z → uniformly_small_element_all O z i → ∀ x,
    main_implication_framework.valuation_condition_on_derivation O True (z i • D i) x ∧ ∀ j, j ≠ i → main_implication_framework.valuation_condition_on_derivation O False (D j) x

def integral_closure_via_monic_poly : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → monic_root_nondeg_deriv z y W → ∀ b,
    IsIntegral (ring z) b → eval_poly_at_point_lift_preservation_main_theorems z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def derivation_integral_closure : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n N : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)),
  IsTranscendenceBasis ℚ z → dual_derivations_lift_preservation_main_theorems D z → uniformly_small_element_all O z i → monic_root_nondeg_deriv z y W →
  z i ^ N / eval_poly_at_point_lift_preservation_main_theorems z y W.derivative ∈ O → (∀ k ≤ N + 1, (D i)^[k] y ∈ O) → ∀ j, ∀ x ∈ O, D j x ∈ O

def option_polynomial_derivations : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g k : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)), dual_derivations_lift_preservation_main_theorems D z →
  monic_root_nondeg_deriv z y W → bounded_univariate_poly_of_mv g W →
    bounded_rational_expression (30 * (g + k + 1) ^ 3) (fun o : Option (Fin n) => o.elim y z) ((D i)^[k] y) ∧
      bounded_rational_expression (4 * g) (fun o : Option (Fin n) => o.elim y z) (eval_poly_at_point_lift_preservation_main_theorems z y W.derivative)

def jacobian_factorization_lift_preservation_main_theorems : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (dual_derivations_lift_preservation_main_theorems d u → ∀ i x, derivative_product d (Function.update u i x) = d i x) ∧ (derivative_product d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, dual_derivations_lift_preservation_main_theorems D u ∧ ∀ u', derivative_product d u' = derivative_product D u' * derivative_product d u)

variable (G : ℕ → ℕ)

def matroid_extension : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), has_rational_expansion g z →
  AlgebraicIndependent ℚ z' → (∀ l, bounded_dependence_with_constant g z (z' l)) → has_rational_expansion (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (bounded_dependence_with_constant h z x → bounded_dependence_with_constant (G h) z' x) ∧ (bounded_dependence_with_constant h z' x → bounded_dependence_with_constant (G h) z x)

def existence_monic_witness : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), has_rational_expansion g z →
  ∃ y W, monic_root_nondeg_deriv z y W ∧ bounded_univariate_poly_of_mv (G g) W ∧ bounded_dependence_with_constant (G g) z y

def lift_with_derivations : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), has_rational_expansion g z → dual_derivations_lift_preservation_main_theorems D z → rationals_and_elements_in_valuation_subring O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, bounded_dependence_with_constant (G g) z x → ∀ j, D j x ∈ O) → ∃ O', compatible_valuation_subring_lift_preservation_main_theorems g z D O O'

def filter_structure_shift_lift_convexity : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), has_rational_expansion g z → dual_derivations_lift_preservation_main_theorems D z → rationals_and_elements_in_valuation_subring O z → c ≠ 0 → bounded_dependence_with_constant g z c →
  O.valuation c < 1 → (∀ x ∈ O, bounded_dependence_with_constant (G g) z x → ∀ j, D j x ∈ O) → ∃ O', compatible_valuation_subring_lift_preservation_main_theorems g z D O O'

def distinguished_elements_valuation : Prop := main_implication_framework.algebraic_element_valuation_transfer → main_implication_framework.derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → derivation_valuation_transfer_lift_preservation_main_theorems
def discriminant_prime_bound : Prop := approximation_condition_weighted_triple_approximation → integral_criterion_valuation → l_function_analytic → derivation_valuation_transfer_lift_preservation_main_theorems → integral_closure_via_monic_poly → derivation_integral_closure
def bounded_dependence_growth : Prop := approximation_condition_weighted_triple_approximation → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → matroid_extension G'
def intermediate_field_evaluation : Prop := approximation_condition_weighted_triple_approximation → dual_derivations_exist_diophantine_approximation_framework_2 → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → Field.field_minimal_polynomial G →
  existence_monic_witness G'
def main_lift_implication : Prop := approximation_condition_weighted_triple_approximation → valuation_polynomial_factorization_lift_preservation_main_theorems → integral_criterion_valuation → l_function_analytic → ramification_height → rational_scaling_and_valuation → derivation_integral_closure →
  option_polynomial_derivations → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → existence_monic_witness G → lift_with_derivations G'
def final_lift_implication : Prop := valuation_polynomial_factorization_lift_preservation_main_theorems → jacobian_factorization_lift_preservation_main_theorems → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → matroid_extension G → lift_with_derivations G →
  filter_structure_shift_lift_convexity G'

end bounded_height_framework.height_bound_valuation_framework
