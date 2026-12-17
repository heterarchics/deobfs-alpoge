module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g M : ℕ}

abbrev indexed_sigma_type (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) : Type :=
  Σ x : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M, Fin (m x)

def sigma_fst_extract {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (s : indexed_sigma_type m) : derivation_rank_kernel_structure g M :=
  Sum.elim id id s.1

def rational_vector_from_integer {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (n : indexed_sigma_type m → Fin g → ℤ) (s : indexed_sigma_type m) : Fin g → ℚ :=
  fun j => (n s j : ℚ) + (((sigma_fst_extract s).1 j : ℕ) : ℚ) / M

def outer_product_matrix_gaussian_theta_transformations {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (n : indexed_sigma_type m → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℚ :=
  ∑ s, Matrix.of fun j k => rational_vector_from_integer n s j * rational_vector_from_integer n s k

def right_component_sum_gaussian_theta_transformations {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (n : indexed_sigma_type m → Fin g → ℤ) : Fin g → ℚ :=
  ∑ s, if s.1.isRight then rational_vector_from_integer n s else 0

def complex_exponential_phase {m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ}
    (n : indexed_sigma_type m → Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ s, ∑ j, rational_vector_from_integer n s j * (((sigma_fst_extract s).2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

def theta_series_at_point (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑' n : {n : indexed_sigma_type m → Fin g → ℤ // outer_product_matrix_gaussian_theta_transformations n = A ∧ right_component_sum_gaussian_theta_transformations n = v},
    complex_exponential_phase n.1

def mv_poly_theta_eval (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : ℂ :=
  ∑ m ∈ P.support, P.coeff m * theta_series_at_point m A v

def archimedean_factor (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ j, ∑ k, (A j k : ℂ) * τ j k +
    2 * Real.pi * Complex.I * ∑ j, (v j : ℂ) * z j)

def sum_elim_theta_map (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ :=
  Sum.elim (theta_series_zero_linear_term M τ) fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def left_degree (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inl c)

def right_degree (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) : ℕ :=
  ∑ c, m (Sum.inr c)

def double_weighted_homogeneous_component (d e : ℕ) (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) :
    MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ :=
  ∑ m ∈ P.support.filter (fun m => left_degree m = d ∧ right_degree m = e),
    monomial m (P.coeff m)

def vanishing_characterization_gaussian_theta_transformations (g M : ℕ) : Prop :=
  ∀ P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ,
    P ∈ vanishing_ideal_gaussian_theta_transformations_2 g M ↔ ∀ (d e : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ),
      symmetric_positive_definite_complex_matrix τ → eval (sum_elim_theta_map M τ z) (double_weighted_homogeneous_component d e P) = 0

def finite_solution_set_gaussian_theta_transformations (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ),
    Set.Finite {n : indexed_sigma_type m → Fin g → ℤ | outer_product_matrix_gaussian_theta_transformations n = A}

def monomial_summability (g M : ℕ) : Prop :=
  0 < M → ∀ (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
    Summable (fun n : indexed_sigma_type m → Fin g → ℤ =>
        ‖complex_exponential_phase n * archimedean_factor (outer_product_matrix_gaussian_theta_transformations n) (right_component_sum_gaussian_theta_transformations n) τ z‖) ∧
      HasSum (fun n : indexed_sigma_type m → Fin g → ℤ =>
          complex_exponential_phase n * archimedean_factor (outer_product_matrix_gaussian_theta_transformations n) (right_component_sum_gaussian_theta_transformations n) τ z)
        (eval (sum_elim_theta_map M τ z) (monomial m 1))

def polynomial_summability (g M : ℕ) : Prop :=
  0 < M → ∀ (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
    Summable (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖mv_poly_theta_eval P galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z‖) ∧
      HasSum (fun galois_representation_structure_sigma_decomposition_and_lattice : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          mv_poly_theta_eval P galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z)
        (eval (sum_elim_theta_map M τ z) P)

def main_convergence_prop_gaussian_theta_transformations_3 : Prop :=
  ∀ g M : ℕ, finite_solution_set_gaussian_theta_transformations g M → monomial_summability g M → polynomial_summability g M

def fourier_uniqueness : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : (ι → ℤ) → ℂ), Summable (fun n => ‖c n‖) →
    (∀ t : ι → ℝ, HasSum (fun n => c n *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ))) 0) → c = 0

def rational_matrix_uniqueness (g : ℕ) : Prop :=
  ∀ (D : ℕ) (c : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → ℂ), 0 < D →
    (∀ galois_representation_structure_sigma_decomposition_and_lattice, c galois_representation_structure_sigma_decomposition_and_lattice ≠ 0 → galois_representation_structure_sigma_decomposition_and_lattice.1.IsSymm ∧ (∀ j k, ((D : ℚ) * galois_representation_structure_sigma_decomposition_and_lattice.1 j k).den = 1) ∧
      ∀ j, ((D : ℚ) * galois_representation_structure_sigma_decomposition_and_lattice.2 j).den = 1) →
    (∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
      Summable (fun galois_representation_structure_sigma_decomposition_and_lattice => ‖c galois_representation_structure_sigma_decomposition_and_lattice * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z‖) ∧
        HasSum (fun galois_representation_structure_sigma_decomposition_and_lattice => c galois_representation_structure_sigma_decomposition_and_lattice * archimedean_factor galois_representation_structure_sigma_decomposition_and_lattice.1 galois_representation_structure_sigma_decomposition_and_lattice.2 τ z) 0) →
    c = 0

def conditional_uniqueness : Prop :=
  fourier_uniqueness → ∀ g : ℕ, rational_matrix_uniqueness g

def subfield_span_property : Prop :=
  ∀ (K : Subfield ℂ) (S ι : Type) [Fintype S] (a : ι → S → ℂ), (∀ j s, a j s ∈ K) →
    ∀ p : S → ℂ, (∀ j, ∑ s, p s * a j s = 0) →
      p ∈ Submodule.span ℂ {q : S → ℂ | (∀ s, q s ∈ K) ∧ ∀ j, ∑ s, q s * a j s = 0}

def denominator_bound_property_gaussian_theta_transformations (g M : ℕ) : Prop :=
  finite_solution_set_gaussian_theta_transformations g M → 0 < M →
    ∀ (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ), theta_series_at_point m A v ∈ cyclotomic_subfield M ∧
      (theta_series_at_point m A v ≠ 0 → A.IsSymm ∧ (∀ j k, (((M ^ 2 : ℕ) : ℚ) * A j k).den = 1) ∧
        ∀ j, (((M ^ 2 : ℕ) : ℚ) * v j).den = 1)

def galois_action_on_evaluation (g M : ℕ) (hM : 0 < M) : Prop :=
  finite_solution_set_gaussian_theta_transformations g M →
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k →
    ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
    ∀ (m : (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ)
      (v : Fin g → ℚ),
      φ (theta_series_at_point m A v) =
        (∏ x ∈ m.support, Sum.elim (twisting_factor M k) (twisting_factor M k) x ^ m x) *
          theta_series_at_point (m.mapDomain (Sum.map σ σ)) A v

def galois_action_on_multivariate_polynomial (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k →
    ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
    ∀ (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ)
      (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ),
      mv_poly_theta_eval (permuted_aeval_hom σ (twisting_factor M k) (P.map (φ : ℂ →+* ℂ))) A v =
        φ (mv_poly_theta_eval P A v)

def galois_equivariance_implies_polynomial_action_gaussian_theta_transformations_2 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), finite_solution_set_gaussian_theta_transformations g M → galois_action_on_evaluation g M hM →
    galois_action_on_multivariate_polynomial g M hM

def coefficient_extraction_commutes_with_galois (g M : ℕ) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) (d e : ℕ),
    double_weighted_homogeneous_component d e (permuted_aeval_hom σ ε (P.map (φ : ℂ →+* ℂ))) =
      permuted_aeval_hom σ ε ((double_weighted_homogeneous_component d e P).map (φ : ℂ →+* ℂ))

def main_conclusion_gaussian_theta_transformations_3 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M), vanishing_characterization_gaussian_theta_transformations g M → finite_solution_set_gaussian_theta_transformations g M →
    polynomial_summability g M → rational_matrix_uniqueness g → denominator_bound_property_gaussian_theta_transformations g M →
    galois_action_on_multivariate_polynomial g M hM → coefficient_extraction_commutes_with_galois g M → invariance_under_permuted_automorphism g M hM

def alternative_main_conclusion_2 : Prop :=
  ∀ g M : ℕ, vanishing_characterization_gaussian_theta_transformations g M → finite_solution_set_gaussian_theta_transformations g M →
    polynomial_summability g M → rational_matrix_uniqueness g → denominator_bound_property_gaussian_theta_transformations g M →
    subfield_span_property → coefficients_in_cyclotomic_subfield g M

end bounded_height_framework_2.gaussian_theta_transformations
