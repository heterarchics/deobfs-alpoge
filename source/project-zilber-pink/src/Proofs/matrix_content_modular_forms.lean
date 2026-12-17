import Mathlib
import Proofs.analytic_foundation_beta
import Proofs.analytic_germ_valuation
import Proofs.eisenstein_series_lattice
import Proofs.weierstrass_p_analytic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.J

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

def unit_coefficient_in_valuation_ring (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ d : ℤ, (∀ i j, d ∣ g i j) → IsUnit d

def matrix_content (g : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Int.gcd (Int.gcd (g 0 0) (g 0 1) : ℤ) (Int.gcd (g 1 0) (g 1 1) : ℤ)

def digit_weighted_with_piecewise_gamma (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![N, 0; 0, 1]

def quadratic_root_matrix (a b c κ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![κ, -c; a, κ + b]

def modular_form_j_invariant_expansion : Prop :=
  ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
    ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (j_invariant_abc_analytic_foundation τ)

def class_polynomial_exists : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : Polynomial (Polynomial ℂ), Φ ≠ 0 ∧
    ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ j_related_by_hecke N x y

def conjecture_main : Prop := modular_form_j_invariant_expansion ∧ class_polynomial_exists

def smith_normal_form_decomposition : Prop :=
  ∀ g : Matrix (Fin 2) (Fin 2) ℤ, unit_coefficient_in_valuation_ring g → 0 < g.det →
    ∃ γ γ' : SL(2, ℤ),
      g = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * digit_weighted_with_piecewise_gamma g.det * (γ : Matrix (Fin 2) (Fin 2) ℤ)

def relation_from_matrix_action : Prop :=
  ∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ), z ∈ bounded_coefficient_condition_bounded_growth_radical → mobius_fixed_point g z w →
    j_related_by_hecke (g.det / (matrix_content g : ℤ) ^ 2).toNat (upper_half_part z) (upper_half_part w)

def matrix_existence_from_relation : Prop :=
  ∀ (N : ℕ) (z w : ℂ), z ∈ bounded_coefficient_condition_bounded_growth_radical → w ∈ bounded_coefficient_condition_bounded_growth_radical → j_related_by_hecke N (upper_half_part z) (upper_half_part w) →
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, unit_coefficient_in_valuation_ring g ∧ g.det = (N : ℤ) ∧ mobius_fixed_point g z w

def matrix_relation_conjecture : Prop := relation_from_matrix_action ∧ matrix_existence_from_relation

def relation_symmetry_hecke_relation_j_invariant : Prop := ∀ (N : ℕ) (x y : ℂ), j_related_by_hecke N x y → j_related_by_hecke N y x

def relation_transitivity_hecke_relation_j_invariant : Prop :=
  ∀ (N M : ℕ) (x y w : ℂ), j_related_by_hecke N x y → j_related_by_hecke M y w → ∃ K : ℕ, j_related_by_hecke K x w

def relation_preserves_property_hecke_relation_j_invariant : Prop := ∀ (N : ℕ) (x y : ℂ), j_related_by_hecke N x y → (j_invariant_of_algebraic_tau x ↔ j_invariant_of_algebraic_tau y)

def relation_axioms : Prop := relation_symmetry_hecke_relation_j_invariant ∧ relation_transitivity_hecke_relation_j_invariant ∧ relation_preserves_property_hecke_relation_j_invariant

def quadratic_root_matrix_properties_hecke_relation_j_invariant : Prop :=
  ∀ (τ : ℂ) (a b c κ : ℤ), τ ∈ bounded_coefficient_condition_bounded_growth_radical → a ≠ 0 →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 →
    (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) → (2 * κ + b = 2 ∨ 2 * κ + b = 3) →
      mobius_fixed_point (quadratic_root_matrix a b c κ) τ τ ∧ unit_coefficient_in_valuation_ring (quadratic_root_matrix a b c κ) ∧
        max 2 ((|b ^ 2 - 4 * a * c| : ℤ) / 4 : ℝ) ≤ ((quadratic_root_matrix a b c κ).det : ℝ) ∧
          (quadratic_root_matrix a b c κ).det ≤ |b ^ 2 - 4 * a * c|

def j_condition_lattice_pair_exists : Prop := ∀ x : ℂ, j_invariant_of_algebraic_tau x ↔ ∃ N : ℕ, 2 ≤ N ∧ j_related_by_hecke N x x

def j_condition_period_pair_scaling : Prop :=
  ∀ x : ℂ, j_invariant_of_algebraic_tau x ↔ ∃ L : PeriodPair, abc_analytic_foundation.P.left_mul_is_lie_hom L = x ∧
    ∃ β : ℂ, β ∉ Set.range (Int.cast : ℤ → ℂ) ∧ ∀ ω ∈ L.lattice, β * ω ∈ L.lattice

def j_combined_conditions : Prop := quadratic_root_matrix_properties_hecke_relation_j_invariant ∧ j_condition_lattice_pair_exists ∧ j_condition_period_pair_scaling

def j_extended_combined_conditions : Prop := smith_normal_form_decomposition ∧ matrix_relation_conjecture ∧ relation_axioms ∧ j_combined_conditions

def j_full_hypothesis : Prop := abc_analytic_foundation.P.galois_sum_bound ∧ abc_analytic_foundation.P.s_unit_equation_bound ∧ abc_analytic_foundation.P.strip_domain_existence ∧ conjecture_main ∧ j_extended_combined_conditions

theorem j_identity_matrix_satisfies : unit_coefficient_in_valuation_ring (1 : Matrix (Fin 2) (Fin 2) ℤ) := fun d h =>
  isUnit_of_dvd_one (by simpa using h 0 0)

theorem j_identity_eq_one : matrix_content (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [matrix_content]

theorem j_det_eq_N (N : ℤ) : (digit_weighted_with_piecewise_gamma N).det = N := by
  simp [digit_weighted_with_piecewise_gamma, Matrix.det_fin_two_of]

theorem j_det_formula (a b c κ : ℤ) : (quadratic_root_matrix a b c κ).det = κ * (κ + b) + a * c := by
  simp [quadratic_root_matrix, Matrix.det_fin_two_of]
  ring

theorem j_special_det_eq_two : (quadratic_root_matrix 1 0 1 1).det = 2 := by
  rw [j_det_formula]; norm_num

theorem j_at_I : mobius_fixed_point (quadratic_root_matrix 1 0 1 1) Complex.I Complex.I := by
  refine ⟨by rw [j_special_det_eq_two]; norm_num, ?_⟩
  simp [quadratic_root_matrix]
  ring_nf
  simp [Complex.I_sq]
  ring

end

end abc_analytic_foundation.J
