import Mathlib
import Proofs.normalized_log_height_2
import Proofs.j_invariant_hecke_relation
import Proofs.ideal_transcendence_geometry

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures

noncomputable section

open MvPolynomial

abbrev mv_polynomial_sum_type_ring (n k : ℕ) : Type := MvPolynomial (Fin n ⊕ Fin k) abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic

def ideal_zero_set_ideal_geometry_conjectures {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∀ F ∈ p, MvPolynomial.aeval P F = 0}

def ideal_zero_set_with_nonvanishing {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ ideal_zero_set_ideal_geometry_conjectures p ∧ ∀ j : Fin k, P (Sum.inr j) ≠ 0}

def ideal_zero_set_complex_points {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∃ Q : Fin n ⊕ Fin k → abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ F ∈ p, MvPolynomial.eval Q F = 0) ∧
    (∀ j : Fin k, Q (Sum.inr j) ≠ 0) ∧ P = fun v => algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (Q v)}

def restrict_to_inl {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) : Fin n → ℂ := fun i => P (Sum.inl i)

def monomial_product_ideal_geometry_conjectures {n k : ℕ} (a : Fin k → ℤ) (P : Fin n ⊕ Fin k → ℂ) : ℂ :=
  ∏ j : Fin k, P (Sum.inr j) ^ (a j)

def is_admissible_prime {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) : Prop :=
  p.IsPrime ∧ ringKrullDim (mv_polynomial_sum_type_ring n k ⧸ p) = 1 ∧ ∀ j : Fin k, MvPolynomial.X (Sum.inr j) ∉ p

def is_separating_ideal {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) : Prop :=
  (∀ (i : Fin n) (c : ℂ), abc_analytic_foundation.is_algebraic_conjugate c → ∃ P ∈ ideal_zero_set_complex_points p, P (Sum.inl i) ≠ c) ∧
  (∀ (i i' : Fin n) (N : ℕ), i ≠ i' → ∃ P ∈ ideal_zero_set_complex_points p, ¬ abc_analytic_foundation.j_related_by_hecke N (P (Sum.inl i)) (P (Sum.inl i'))) ∧
  ∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ ideal_zero_set_complex_points p, monomial_product_ideal_geometry_conjectures a P ≠ 1

def monomial_constant_on_locus {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (a : Fin k → ℤ) : Prop :=
  ∃ c : ℂ, ∀ P ∈ ideal_zero_set_complex_points p, monomial_product_ideal_geometry_conjectures a P = c

def bad_pair_set {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ ideal_zero_set_ideal_geometry_conjectures p ∧ ∃ i i' i₂ i₂' : Fin n, s(i, i') ≠ s(i₂, i₂') ∧
    abc_analytic_foundation.weight_partition (restrict_to_inl P) i i' ∧ abc_analytic_foundation.weight_partition (restrict_to_inl P) i₂ i₂'}

def torsion_point_set {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ ideal_zero_set_with_nonvanishing p ∧ (∃ i i' : Fin n, abc_analytic_foundation.weight_partition (restrict_to_inl P) i i') ∧
    ∃ a : Fin k → ℤ, a ≠ 0 ∧ monomial_product_ideal_geometry_conjectures a P = 1}

def rank_two_torsion_set {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ ideal_zero_set_with_nonvanishing p ∧ ∃ a a' : Fin k → ℤ, LinearIndependent ℤ ![a, a'] ∧
    monomial_product_ideal_geometry_conjectures a P = 1 ∧ monomial_product_ideal_geometry_conjectures a' P = 1}

def universal_condition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p → is_separating_ideal p → (bad_pair_set p).Finite

def conjecture_torsion_finite : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p → is_separating_ideal p → (torsion_point_set p).Finite

def exists_renaming_subgroup : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ ideal_zero_set_complex_points p, monomial_product_ideal_geometry_conjectures a P ≠ 1) →
    (∃ j₀ : Fin k, ∀ a : Fin k → ℤ, a ≠ 0 → a j₀ = 0 → ¬ monomial_constant_on_locus p a) → (rank_two_torsion_set p).Finite

def conjecture_rank_two_finite : Prop :=
  ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ ideal_zero_set_complex_points p, monomial_product_ideal_geometry_conjectures a P ≠ 1) → (rank_two_torsion_set p).Finite

def conjecture_union_finite : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → elliptic_torsion_conjecture.height_bound_property_elliptic_torsion_conjecture A B →
    ∀ (n k : ℕ) (p : Ideal (mv_polynomial_sum_type_ring n k)), is_admissible_prime p → is_separating_ideal p → (rank_two_torsion_set p).Finite →
      (bad_pair_set p ∪ torsion_point_set p ∪ rank_two_torsion_set p).Finite

end

end ideal_geometry_conjectures
