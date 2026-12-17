module
public import Proofs.mod_p_galois_torsion

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds

open diophantine_approximation_height_bounds Real Module Matrix MvPolynomial
open scoped Classical

variable {p : ℕ}

abbrev p_adic_index_type (p : ℕ) : Type := Option (Bool × (Fin 2 → ZMod 2) × (Fin 2 → ZMod p))

noncomputable def period_pair_eval (Λ : PeriodPair) : p_adic_index_type p → ℂ
  | none => Λ.g₂ / 2
  | some (false, h, a) => Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a)
  | some (true, h, a) => Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a)

def triple_index_map (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p) : Fin 3 → p_adic_index_type p :=
  ![some (false, h, a), some (true, h, a), none]

noncomputable def composed_polynomial (Q : ℕ → MvPolynomial (Fin 3) ℤ) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (a k : ℕ) [NeZero p] : MvPolynomial (p_adic_index_type p) ℤ :=
  ∑ m : Matrix (Fin 2) (Fin 2) (ZMod p),
    (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none)) *
      ∑ r ∈ Finset.range (k + 1), C ((k.choose r * a ^ (k - r) : ℕ) : ℤ) *
        rename (triple_index_map ![1, 0] (m 0)) (Q r) * rename (triple_index_map ![0, 1] (m 1)) (Q (k - r))

def matrix_action_on_points (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : p_adic_index_type p → p_adic_index_type p
  | none => none
  | some (e, h, a) => some (e, h, a ᵥ* g)

def poly_coefficient_sum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs

def rational_denominator_nonunit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (a : Fin 2 → ZMod p), 3 ≤ p →
    sum_of_two_lattice_shifts Λ ![1, 0] a ∉ Λ.lattice ∧ sum_of_two_lattice_shifts Λ ![0, 1] a ∉ Λ.lattice

def iterated_deriv_expansion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a : ℂ) (k : ℕ),
    3 ≤ p → directional_derivative_of_weierstrass_sum Λ c ![1, a] k = ∑ m, c m * ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℂ) * a ^ (k - r) * iteratedDeriv r Λ.weierstrassP (sum_of_two_lattice_shifts Λ ![1, 0] (m 0)) *
        iteratedDeriv (k - r) Λ.weierstrassP (sum_of_two_lattice_shifts Λ ![0, 1] (m 1))

def main_implication_1_polynomial_coefficient_valuation_bounds : Prop := rational_denominator_nonunit → iterated_deriv_expansion

def derivative_polynomial_representation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → (∀ r, ∀ z ∉ Λ.lattice, iteratedDeriv r Λ.weierstrassP z =
      aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] (Q r)) →
    directional_derivative_of_weierstrass_sum Λ (∑ i, (b i : ℂ) • fun m => sum_weierstrass_p_squared Λ (S i m)) ![1, (a : ℕ)] k =
      aeval (period_pair_eval Λ) (composed_polynomial Q S b a k)

def main_implication_2_polynomial_coefficient_valuation_bounds : Prop := rational_denominator_nonunit → iterated_deriv_expansion → derivative_polynomial_representation

def distance_structure_power_of_two_bounds : Prop :=
  ∀ (σ τ : Type) (f : σ → τ),
    (∀ (ι : Type) (s : Finset ι) (P : ι → MvPolynomial σ ℤ), poly_coefficient_sum (∑ i ∈ s, P i) ≤ ∑ i ∈ s, poly_coefficient_sum (P i)) ∧
    (∀ P Q : MvPolynomial σ ℤ, poly_coefficient_sum (P * Q) ≤ poly_coefficient_sum P * poly_coefficient_sum Q) ∧
    (∀ P : MvPolynomial σ ℤ, poly_coefficient_sum (rename f P) ≤ poly_coefficient_sum P) ∧
    (∀ c : ℤ, poly_coefficient_sum (C c : MvPolynomial σ ℤ) = c.natAbs) ∧ ∀ i : σ, poly_coefficient_sum (X i : MvPolynomial σ ℤ) = 1

def degree_and_coefficient_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    (∀ r, (Q r).totalDegree ≤ r + 1 ∧ poly_coefficient_sum (Q r) ≤ 7 ^ r * r.factorial) → N ≤ p ^ 4 →
    (∀ i, |b i| ≤ 2 ^ T) → a ≤ T → k < T →
      (composed_polynomial Q S b a k).totalDegree ≤ T + 3 ∧
        poly_coefficient_sum (composed_polynomial Q S b a k) ≤ 7 * p ^ 10 * (14 * T ^ 2) ^ T

def main_implication_3_polynomial_coefficient_valuation_bounds : Prop := distance_structure_power_of_two_bounds → degree_and_coefficient_bound

def matrix_action_triple_index_compat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ)
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)), IsUnit g → (∀ i m, S i (m * g) = (S i m).image (· ᵥ* g)) →
      rename (matrix_action_on_points g) (composed_polynomial Q S b a k) = composed_polynomial Q S b a k

def galois_fixed_implies_in_field : Prop :=
  ∀ (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) (x : hypothesis_bundle_discriminant_height_main), (∀ σ ∈ L.fixingSubgroup, σ x = x) → x ∈ L

def algebraic_integrality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (Q : ℕ → MvPolynomial (Fin 3) ℤ) (N : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    j_invariant_galois_condition L j Λ A → (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
      ∃ γ : L, ((γ : hypothesis_bundle_discriminant_height_main) : ℂ) = aeval (period_pair_eval Λ) (composed_polynomial Q S b a k)

def galois_fixed_implies_algebraic_integrality : Prop := galois_fixed_implies_in_field → matrix_action_triple_index_compat → algebraic_integrality

def log_polynomial_growth_bound : Prop :=
  ∀ (d p T : ℕ) (h : ℝ), 1 ≤ p → 1 ≤ T → T ≤ p ^ 2 → 0 ≤ h →
    d * Real.log (7 * p ^ 10 * (14 * T ^ 2) ^ T) + loc_scale d h p / 10 * (T + 3) ≤ loc_scale d h p ^ 2 * T / 10

def coefficient_sum_log_monotonicity : Prop :=
  weierstrass_differential_operator_2 → period_lower_bound_and_baker_type → derivative_polynomial_representation → degree_and_coefficient_bound → algebraic_integrality →
    log_polynomial_growth_bound → vanishing_or_lower_bound_dichotomy

end valuation_height_bounds_4.main_result_and_hypothesis_chain.polynomial_coefficient_valuation_bounds
