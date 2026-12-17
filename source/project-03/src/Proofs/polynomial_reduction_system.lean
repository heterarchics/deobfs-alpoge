module
public import Proofs.sparse_poly_ops
public import Proofs.polynomial_division_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

def aeval_substitution {n : ℕ} (lam : Fin n → ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
  aeval (Fin.lastCases (∑ l, C (lam l) * X l) X)

structure reduction_data_gaussian_theta_transformations (n : ℕ) where
  linear_form_to_mv_polynomial : Fin n → ℤ
  others : Finset (Fin n)
  degree : ℕ
  leading : MvPolynomial (Fin (n + 1)) ℤ
  remainder : MvPolynomial (Fin (n + 1)) ℤ
  denominator : MvPolynomial (Fin (n + 1)) ℤ
  cramer_vector : Fin n → MvPolynomial (Fin (n + 1)) ℤ
  discriminant : MvPolynomial (Fin (n + 1)) ℤ
  bezout_coeff_a_bezout_coefficients_and_padic_valuation : MvPolynomial (Fin (n + 1)) ℤ
  bezout_coeff_b_bezout_coefficients_and_padic_valuation : MvPolynomial (Fin (n + 1)) ℤ

namespace reduction_data_gaussian_theta_transformations

variable {n : ℕ} (s : reduction_data_gaussian_theta_transformations n)

def is_main_variable_polynomial_reduction_system (v : Fin (n + 1)) : Prop := v ≠ Fin.last n ∧ ∀ x ∈ s.others, v ≠ x.castSucc

def is_secondary_variable (v : Fin (n + 1)) : Prop := ∀ x ∈ s.others, v ≠ x.castSucc

def evaluate_polynomial : MvPolynomial (Fin (n + 1)) ℤ :=
  s.leading * X (Fin.last n) ^ s.degree + s.remainder

def side_polynomial (x : Fin n) : MvPolynomial (Fin (n + 1)) ℤ :=
  s.denominator * X x.castSucc - s.cramer_vector x

def equations : Set (MvPolynomial (Fin (n + 1)) ℤ) :=
  insert s.evaluate_polynomial (s.side_polynomial '' s.others)

def monic_homogeneous_degree_condition : Prop :=
  0 < s.degree ∧ (∀ v ∈ s.leading.vars, s.is_main_variable_polynomial_reduction_system v) ∧
    (∀ v ∈ s.remainder.vars, s.is_secondary_variable v) ∧ s.remainder.degreeOf (Fin.last n) < s.degree ∧
    (∀ v ∈ s.denominator.vars, s.is_main_variable_polynomial_reduction_system v) ∧
    (∀ x ∈ s.others, ∀ v ∈ (s.cramer_vector x).vars, s.is_secondary_variable v) ∧
    (∀ v ∈ s.discriminant.vars, s.is_main_variable_polynomial_reduction_system v) ∧
    s.bezout_coeff_a_bezout_coefficients_and_padic_valuation * s.evaluate_polynomial +
      s.bezout_coeff_b_bezout_coefficients_and_padic_valuation * pderiv (Fin.last n) s.evaluate_polynomial = s.discriminant

def hyperbolic_graph_data (P : Ideal (MvPolynomial (Fin n) ℤ)) : Prop :=
  s.monic_homogeneous_degree_condition ∧ aeval_substitution s.linear_form_to_mv_polynomial s.evaluate_polynomial ∈ P ∧
    (∀ x ∈ s.others, aeval_substitution s.linear_form_to_mv_polynomial (s.side_polynomial x) ∈ P) ∧
    aeval_substitution s.linear_form_to_mv_polynomial s.leading ∉ P ∧ aeval_substitution s.linear_form_to_mv_polynomial s.denominator ∉ P ∧
    aeval_substitution s.linear_form_to_mv_polynomial s.discriminant ∉ P ∧
    ∀ f : MvPolynomial (Fin (n + 1)) ℤ, (∀ v ∈ f.vars, s.is_secondary_variable v) →
      f.degreeOf (Fin.last n) < s.degree → aeval_substitution s.linear_form_to_mv_polynomial f ∈ P → f = 0

def validity_conditions_ring_homomorphism_compatibility (Δ : MvPolynomial (Fin (n + 1)) ℤ) (ρ opaque_composition_as_main_hypothesis : List (MvPolynomial (Fin n) ℤ)) :
    Prop :=
  s.monic_homogeneous_degree_condition ∧ s.leading ∣ Δ ∧ s.denominator ∣ Δ ∧ s.discriminant ∣ Δ ∧
    pderiv (Fin.last n) s.evaluate_polynomial * s.denominator ^ s.others.card ∣ Δ ∧
    (∀ f ∈ ρ, Δ * rename Fin.castSucc f ∈ Ideal.span s.equations) ∧
    (∃ N : ℕ, ∀ e ∈ s.equations,
      aeval_substitution s.linear_form_to_mv_polynomial Δ ^ N * aeval_substitution s.linear_form_to_mv_polynomial e ^ N ∈ Ideal.ofList (ρ ++ opaque_composition_as_main_hypothesis)) ∧
    aeval_substitution s.linear_form_to_mv_polynomial Δ ∉ Ideal.ofList (ρ ++ opaque_composition_as_main_hypothesis)

end reduction_data_gaussian_theta_transformations

def coefficient_extraction_gaussian_theta_transformations : Prop :=
  mv_poly_eval_ring_hom_properties →
    (∀ (n : ℕ) (f : MvPolynomial (Fin n) ℤ), ∃ c : sparse_poly_ops, c.mv_to_poly_equiv n = f ∧
      ∀ t ∈ c, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i) ∧
    ∀ (n : ℕ) (l : List sparse_poly_ops) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (sparse_poly_ops.mv_to_poly_equiv n)) →
      ∃ cs : List sparse_poly_ops, cs.length = l.length ∧ (sparse_poly_ops.sparse_poly_sum_products (cs.zip l)).mv_to_poly_equiv n = f

def noetherian_minimal_prime_property : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I P : Ideal R), P ∈ I.minimalPrimes →
    ∃ σ ∉ P, ∀ f ∈ P, ∃ N : ℕ, (σ * f) ^ N ∈ I

def minimal_prime_avoids_constants_gaussian_theta_transformations_3 : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℤ)), (∀ c : ℤ, C c ∈ I → c = 0) →
    ∃ P ∈ I.minimalPrimes, ∀ c : ℤ, C c ∈ P → c = 0

def algebraic_independence_decomposition_gaussian_theta_transformations_3 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (n : ℕ) (x : Fin n → L),
    ∃ (S : Finset (Fin n)) (lam : Fin n → ℤ), AlgebraicIndependent ℤ (fun i : S => x i) ∧
      IsAlgebraic (IntermediateField.adjoin ℚ (x '' S)) (∑ i, (lam i : L) * x i) ∧
      ∀ i, x i ∈ IntermediateField.adjoin (IntermediateField.adjoin ℚ (x '' S))
        {∑ i, (lam i : L) * x i}

def integral_element_denominator_clearing : Prop :=
  ∀ (A L : Type) [CommRing A] [IsDomain A] [CharZero A] [Field L] [Algebra A L],
    Function.Injective (algebraMap A L) → ∀ w : L, IsAlgebraic A w → ∀ (k : ℕ) (z : Fin k → L),
    (∀ i, z i ∈ Subfield.closure (Set.range (algebraMap A L) ∪ {w})) →
    ∃ g : Polynomial A, 0 < g.natDegree ∧ Polynomial.aeval w g = 0 ∧
      (∀ r : Polynomial A, Polynomial.aeval w r = 0 → r.natDegree < g.natDegree → r = 0) ∧
      ∃ (δ : A) (h : Fin k → Polynomial A), δ ≠ 0 ∧
        (∀ i, algebraMap A L δ * z i = Polynomial.aeval w (h i)) ∧
        ∃ (D : A) (U B : Polynomial A), D ≠ 0 ∧
          U * g + B * Polynomial.derivative g = Polynomial.C D

def prime_ideal_has_structured_witness : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)), P.IsPrime → (∀ c : ℤ, C c ∈ P → c = 0) →
    ∃ s : reduction_data_gaussian_theta_transformations n, s.hyperbolic_graph_data P

def implication_chain_one_gaussian_theta_transformations : Prop :=
  algebraic_independence_decomposition_gaussian_theta_transformations_3 → integral_element_denominator_clearing → prime_ideal_has_structured_witness

def leading_coefficient_power_in_span : Prop :=
  ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) ℤ)) (s : reduction_data_gaussian_theta_transformations n), s.hyperbolic_graph_data P →
    ∀ f ∈ P, ∃ k : ℕ, (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations

def implication_chain_two_gaussian_theta_transformations : Prop :=
  multivariate_division_by_delta_property → univariate_division_by_monic_property → leading_coefficient_power_in_span

def list_ideal_structured_witness : Prop :=
  ∀ (n : ℕ) (ρ opaque_composition_as_main_hypothesis : List (MvPolynomial (Fin n) ℤ)),
    (∀ c : ℤ, C c ∈ Ideal.ofList (ρ ++ opaque_composition_as_main_hypothesis) → c = 0) →
    ∃ (s : reduction_data_gaussian_theta_transformations n) (Δ : MvPolynomial (Fin (n + 1)) ℤ), s.validity_conditions_ring_homomorphism_compatibility Δ ρ opaque_composition_as_main_hypothesis

def implication_chain_three_gaussian_theta_transformations_3 : Prop :=
  noetherian_minimal_prime_property → minimal_prime_avoids_constants_gaussian_theta_transformations_3 → prime_ideal_has_structured_witness → leading_coefficient_power_in_span →
    list_ideal_structured_witness

def check_function_completeness : Prop :=
  ∀ (n : ℕ) (ρ opaque_composition_as_main_hypothesis : List sparse_poly_ops),
    (∀ c : ℤ, C c ∈ Ideal.ofList ((ρ ++ opaque_composition_as_main_hypothesis).map (sparse_poly_ops.mv_to_poly_equiv n)) → c = 0) →
    ∃ s : system_state, s.check n ρ opaque_composition_as_main_hypothesis = true ∧
      (s.delta_expansion n).mv_to_poly_equiv n ∉ Ideal.ofList ((ρ ++ opaque_composition_as_main_hypothesis).map (sparse_poly_ops.mv_to_poly_equiv n))

def implication_chain_four_gaussian_theta_transformations : Prop :=
  mv_poly_eval_ring_hom_properties → coefficient_extraction_gaussian_theta_transformations → list_ideal_structured_witness → check_function_completeness

def implication_chain_five_gaussian_theta_transformations : Prop :=
  mv_poly_eval_ring_hom_properties → coefficient_extraction_gaussian_theta_transformations → check_function_completeness → existence_property_gaussian_theta_transformations

end bounded_height_framework.gaussian_theta_transformations
