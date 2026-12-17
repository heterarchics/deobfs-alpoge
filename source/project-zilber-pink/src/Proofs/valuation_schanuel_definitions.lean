import Proofs.matrix_determinant_diophantine

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
open MvPolynomial
open W hiding is_p_adic_valuation_cond derivation_logarithmic_derivative_integrality dual_galois_extension_property schanuel_type_statement
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

section
variable {e : ℕ} (t : Fin e → ℂ)
def is_p_adic_valuation_cond (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ algebraic_closure_Q_in_C) → ∀ ρ : ℂ,
  (ρ * eval t p ∈ O ↔ ∀ μ, ρ * p.coeff μ ∈ O)
def derivation_logarithmic_derivative_integrality (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, is_p_adic_valuation_cond t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def schanuel_type_statement : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) algebraic_closure_Q_in_C k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, is_p_adic_valuation_cond t O → a ∈ O) →
  weight_exception_sum_bound t 2 (Real.exp B) a → structure_ambient_group_axioms (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def dual_galois_extension_property : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → derivation_logarithmic_derivative_integrality t δ 1 (main_structure_holds t) ∧ ∀ (E : IntermediateField (main_structure_holds t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (main_structure_holds t) E → FiniteDimensional E E' → derivation_logarithmic_derivative_integrality t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → derivation_logarithmic_derivative_integrality t δ (ν * μ) E'.toSubfield

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation
