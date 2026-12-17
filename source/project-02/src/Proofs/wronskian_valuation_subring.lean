import Proofs.algebraic_independence_bounding
import Proofs.dual_derivations_transcendence_2

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def n_residue_valuation_subring (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : ℚ, algebraMap ℚ K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def derivative_product (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) : K := (Matrix.of fun i j => δ j (u i)).det

def rationals_and_elements_in_valuation_subring {ι : Type} (O : ValuationSubring K) (t : ι → K) : Prop := (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def valuation_condition_on_derivation (O : ValuationSubring K) (strict : Prop) (D : Derivation ℚ K K) (g : K) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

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
  n_residue_valuation_subring n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, bounded_dependence_with_constant g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def valuation_polynomial_factorization_lift_preservation_main_theorems : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), rationals_and_elements_in_valuation_subring O z → c ≠ 0 → bounded_height_number_field_structure h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), bounded_height_number_field_structure (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def rational_scaling_and_valuation : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → uniformly_small_element_all O z i → n_residue_valuation_subring n O

def derivation_valuation_transfer_lift_preservation_main_theorems : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → dual_derivations_lift_preservation_main_theorems D z → uniformly_small_element_all O z i → ∀ x,
    valuation_condition_on_derivation O True (z i • D i) x ∧ ∀ j, j ≠ i → valuation_condition_on_derivation O False (D j) x

def integral_closure_via_monic_poly : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → monic_root_nondeg_deriv z y W → ∀ b,
    IsIntegral (ring z) b → eval_poly_at_point_lift_preservation_main_theorems z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def jacobian_factorization_lift_preservation_main_theorems : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (dual_derivations_lift_preservation_main_theorems d u → ∀ i x, derivative_product d (Function.update u i x) = d i x) ∧ (derivative_product d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, dual_derivations_lift_preservation_main_theorems D u ∧ ∀ u', derivative_product d u' = derivative_product D u' * derivative_product d u)

def existence_field_extension_field_extension_transfer : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ zero_preserving_map w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def transfer_property_field_extension_transfer : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), zero_preserving_map w x → (∀ i ∉ T, aeval w (ρ i) = 0) → jacobian_nondegeneracy_algebraic_independence_bounding T ρ x → jacobian_nondegeneracy_algebraic_independence_bounding T ρ w

variable (G : ℕ → ℕ)

def finite_solution_bound : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ), Fintype.card E.τ ≤ g →
  {f | bounded_dependence_with_constant g E.y f}.Finite ∧ {f | bounded_dependence_with_constant g E.y f}.ncard ≤ G g

def matroid_extension : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), has_rational_expansion g z →
  AlgebraicIndependent ℚ z' → (∀ l, bounded_dependence_with_constant g z (z' l)) → has_rational_expansion (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (bounded_dependence_with_constant h z x → bounded_dependence_with_constant (G h) z' x) ∧ (bounded_dependence_with_constant h z' x → bounded_dependence_with_constant (G h) z x)

def existence_monic_witness : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), has_rational_expansion g z →
  ∃ y W, monic_root_nondeg_deriv z y W ∧ bounded_univariate_poly_of_mv (G g) W ∧ bounded_dependence_with_constant (G g) z y

def filter_structure_shift_lift_convexity : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), has_rational_expansion g z → dual_derivations_lift_preservation_main_theorems D z → rationals_and_elements_in_valuation_subring O z → c ≠ 0 → bounded_dependence_with_constant g z c →
  O.valuation c < 1 → (∀ x ∈ O, bounded_dependence_with_constant (G g) z x → ∀ j, D j x ∈ O) → ∃ O', compatible_valuation_subring_lift_preservation_main_theorems g z D O O'

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
