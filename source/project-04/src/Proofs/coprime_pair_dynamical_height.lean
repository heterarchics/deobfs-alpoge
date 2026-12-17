import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_comparison_framework

open MvPolynomial

structure coprime_homogeneous_pair (K : Type) [Field K] (de : ℕ) where
  F : MvPolynomial (Fin 2) K
  G : MvPolynomial (Fin 2) K
  is_homogeneous_3 : F.IsHomogeneous de
  is_homogeneous_2 : G.IsHomogeneous de
  lie_module_property : ∀ v : Fin 2 → AlgebraicClosure K, v ≠ 0 →
    MvPolynomial.aeval v F ≠ 0 ∨ MvPolynomial.aeval v G ≠ 0

variable {K : Type} [Field K] {de : ℕ}

noncomputable def coprime_homogeneous_pair.base_tag_true (f : coprime_homogeneous_pair K de) (v : Fin 2 → K) : Fin 2 → K :=
  ![MvPolynomial.eval v f.F, MvPolynomial.eval v f.G]

def option_to_vector : Option K → Fin 2 → K
  | some a => ![a, 1]
  | none => ![1, 0]

noncomputable def matrix_row_to_linear_form (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    MvPolynomial (Fin 2) K :=
  ∑ j, C (M i j) * X j

noncomputable def linear_substitution_of_pair (u : GL (Fin 2) K) (F G : MvPolynomial (Fin 2) K) (i : Fin 2) :
    MvPolynomial (Fin 2) K :=
  C ((u : Matrix (Fin 2) (Fin 2) K) i 0) *
      bind₁ (matrix_row_to_linear_form ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) F +
    C ((u : Matrix (Fin 2) (Fin 2) K) i 1) *
      bind₁ (matrix_row_to_linear_form ((u⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) G

noncomputable def coefficient_matrix_height_comparison_framework (de : ℕ) (P : Fin 2 → MvPolynomial (Fin 2) K) :
    Fin 2 × Fin (de + 1) → K :=
  fun p => (P p.1).coeff (Finsupp.single 0 (p.2 : ℕ) + Finsupp.single 1 (de - (p.2 : ℕ)))

section NumberField

variable [NumberField K]

noncomputable def log_height_of_coefficients (de : ℕ) (P : Fin 2 → MvPolynomial (Fin 2) K) : ℝ :=
  Height.logHeight (coefficient_matrix_height_comparison_framework de P)

noncomputable def dynamical_height (f : coprime_homogeneous_pair K de) (x : Option K) : ℝ :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ => Height.logHeight (f.base_tag_true^[n] (option_to_vector x)) / (de : ℝ) ^ n)

noncomputable def size (f : coprime_homogeneous_pair K de) : ℝ :=
  (Module.finrank ℚ K : ℝ) + ⨅ u : GL (Fin 2) K, log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G)

end NumberField

def growth_param_conditions (de : ℕ) : Prop :=
  ∃ B C η : ℝ, 0 < B ∧ 0 < C ∧ 0 < η ∧
    ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de),
      (∃ T : Finset (Option K), B < (T.card : ℝ) ∧ ∀ x ∈ T, dynamical_height f x ≤ η * size f) →
      size f ≤ C * (Module.finrank ℚ K : ℝ) *
        (1 + Real.log |((NumberField.discr K : ℤ) : ℝ)|)

def submodule_weight_bounds (de : ℕ) : Prop :=
  2 ≤ de → growth_param_conditions de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)),
        (∀ x ∈ T, dynamical_height f x ≤
            size f / ((c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ))) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end height_comparison_framework
