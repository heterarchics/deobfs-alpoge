import Mathlib
import Proofs.normalized_log_height
import Proofs.j_invariant_hecke_relation
import Proofs.ideal_transcendence_geometry

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace roth_type_height_bounds

open NumberField IsDedekindDomain

noncomputable section

open Classical in
def height_product_over_separating_places (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if ∃ i j : ι, v.valuation K (x i) ≠ v.valuation K (x j) then (Ideal.absNorm v.asIdeal : ℝ) else 1

def normalized_log_height_roth_type_height_bounds (K : Type) [Field K] [NumberField K] {ι : Type} (x : ι → K) : ℝ :=
  Real.log (height_product_over_separating_places K x) / (Module.finrank ℚ K : ℝ)

def upper_bound_expression (A : ℝ) (B : ℕ) (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    {ι : Type} (x : ι → K) : ℝ :=
  A * (normalized_log_height_roth_type_height_bounds K x + elliptic_torsion_conjecture.normalized_log_discriminant_elliptic_torsion_conjecture K) + A * (Module.finrank ℚ K : ℝ) ^ B * (1 + elliptic_torsion_conjecture.normalized_log_discriminant_elliptic_torsion_conjecture K₀)

def relative_Roth_type_statement : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, (∀ i, x i ≠ 0) →
      ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (x i / x j) ≤ upper_bound_expression A B K₀ K x

def absolute_Roth_type_statement : Prop :=
  ∀ m : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K : Type) [Field K] [NumberField K] (x : Fin (m + 1) → K),
    (∀ i, x i ≠ 0) → ∑ i, x i = 0 → ∃ i j : Fin (m + 1), i ≠ j ∧
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (x i / x j) ≤ A * (normalized_log_height_roth_type_height_bounds K x + elliptic_torsion_conjecture.normalized_log_discriminant_elliptic_torsion_conjecture K + (Module.finrank ℚ K : ℝ) ^ B)

def s_unit_equation_conjecture : Prop :=
  ∀ m μ : ℕ, ∃ (A : ℝ) (B : ℕ), ∀ (K₀ K : Type) [Field K₀] [NumberField K₀] [Field K] [NumberField K]
    [Algebra K₀ K], Module.finrank K₀ K ≤ μ → ∀ x : Fin (m + 1) → K, ∑ i, x i = 0 →
      (∀ S : Finset (Fin (m + 1)), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, x i ≠ 0) →
        ∀ i j : Fin (m + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (x i / x j) ≤ upper_bound_expression A B K₀ K x

def s_unit_eq_implies_main : Prop := s_unit_equation_conjecture → relative_Roth_type_statement

def s_alt_implies_main : Prop := absolute_Roth_type_statement → relative_Roth_type_statement

def monomial_two_var {F : Type} [Field F] {n : ℕ} (a : Fin n → ℤ) (x : Fin n → F) : F := ∏ i, x i ^ a i

def toroidal_decomposition_data {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ i : Fin n, MvPolynomial.X i ∉ q

def param_growth {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | x ∈ abc_analytic_foundation.complex_affine_variety q ∧ ∀ i, x i ≠ 0}

def span_dimension {n : ℕ} (Y : Set (Fin n → ℂ)) : ℕ :=
  Module.finrank ℤ (Submodule.span ℤ {a : Fin n → ℤ | ∀ x ∈ Y, monomial_two_var a x = 1})

def codimension_irreducible_component_dimension_3 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  (n : ℤ) - (span_dimension (param_growth q) : ℤ) - (ideal_geometry_conjectures.ideal_transcendence_degree q : ℤ)

def s_finiteness_of_unit_exponents : Prop :=
  relative_Roth_type_statement → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), toroidal_decomposition_data p →
    ∃ S : Finset (Fin n → ℤ), (∀ a ∈ S, a ≠ 0) ∧
      ∀ (Λ : Submodule ℤ (Fin n → ℤ)) (q : Ideal (MvPolynomial (Fin n) ℂ)), toroidal_decomposition_data q → p ≤ q →
        (∀ a ∈ Λ, ∀ x ∈ param_growth q, monomial_two_var a x = 1) →
        ideal_geometry_conjectures.ideal_transcendence_degree p < ideal_geometry_conjectures.ideal_transcendence_degree q + Module.finrank ℤ Λ →
          ∃ a ∈ S, ∀ x ∈ param_growth q, monomial_two_var a x = 1

def s_cofinal_finite_cover : Prop :=
  relative_Roth_type_statement → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), toroidal_decomposition_data p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, toroidal_decomposition_data q ∧ p ≤ q ∧ codimension_irreducible_component_dimension_3 q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), toroidal_decomposition_data q → p ≤ q → codimension_irreducible_component_dimension_3 q < e → ∃ q' ∈ Qs, q' ≤ q

def minimal_prime_finite : Prop :=
  relative_Roth_type_statement → ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), toroidal_decomposition_data p →
    {q : Ideal (MvPolynomial (Fin n) ℂ) | toroidal_decomposition_data q ∧ p ≤ q ∧
      ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), toroidal_decomposition_data q' → p ≤ q' → q' < q →
        codimension_irreducible_component_dimension_3 q < codimension_irreducible_component_dimension_3 q'}.Finite

theorem zero_ideal_is_prime_no_vars (n : ℕ) : toroidal_decomposition_data (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) :=
  ⟨Ideal.isPrime_bot, fun i h => MvPolynomial.X_ne_zero i (Ideal.mem_bot.1 h)⟩

theorem monomial_prod_mul {F : Type} [Field F] {n : ℕ} (a b : Fin n → ℤ) (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    monomial_two_var (a + b) x = monomial_two_var a x * monomial_two_var b x := by
  unfold monomial_two_var
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem monomial_prod_zero {F : Type} [Field F] {n : ℕ} (x : Fin n → F) : monomial_two_var 0 x = 1 := by
  simp [monomial_two_var]

end

end roth_type_height_bounds
