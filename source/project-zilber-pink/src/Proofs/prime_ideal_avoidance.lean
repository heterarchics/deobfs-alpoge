import Mathlib
import Proofs.roth_type_s_unit_equation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_degree_and_diophantine_approximation

noncomputable section

def fin_prefix {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin a → ℂ := fun i => P (Fin.castAdd n i)

def fin_suffix {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin n → ℂ := fun j => P (Fin.natAdd a j)

def Sub (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ j : Fin n, MvPolynomial.X (Fin.natAdd a j) ∉ q

def variety_set_with_nonvanishing_coords (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Set (Fin (a + n) → ℂ) :=
  {P | P ∈ abc_analytic_foundation.complex_affine_variety q ∧ ∀ j : Fin n, fin_suffix P j ≠ 0}

def codimension_irreducible_component_dimension_3 (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : ℤ :=
  ((sInf {r : ℕ | ideal_geometry_conjectures.bounded_coordinate_growth (fin_prefix '' variety_set_with_nonvanishing_coords a n q) r} : ℕ) : ℤ) +
    ((n : ℤ) - (roth_type_height_bounds.span_dimension (fin_suffix '' variety_set_with_nonvanishing_coords a n q) : ℤ)) - (ideal_geometry_conjectures.ideal_transcendence_degree q : ℤ)

def s_cofinal_finite_cover : Prop :=
  roth_type_height_bounds.relative_Roth_type_statement → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (a + n)) ℂ)),
      (∀ q ∈ Qs, Sub a n q ∧ p ≤ q ∧ codimension_irreducible_component_dimension_3 a n q < e) ∧
        ∀ q, Sub a n q → p ≤ q → codimension_irreducible_component_dimension_3 a n q < e → ∃ q' ∈ Qs, q' ≤ q

def minimal_prime_finite : Prop :=
  roth_type_height_bounds.relative_Roth_type_statement → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    {q | Sub a n q ∧ p ≤ q ∧ ∀ q', Sub a n q' → p ≤ q' → q' < q → codimension_irreducible_component_dimension_3 a n q < codimension_irreducible_component_dimension_3 a n q'}.Finite

theorem bottom_ideal_is_sub (a n : ℕ) : Sub a n ⊥ :=
  ⟨Ideal.isPrime_bot, fun _ h => MvPolynomial.X_ne_zero _ (Ideal.mem_bot.1 h)⟩

end

end transcendence_degree_and_diophantine_approximation
