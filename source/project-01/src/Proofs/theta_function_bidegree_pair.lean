module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def theta_function_gaussian_theta_transformations_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ :=
  Sum.elim (theta_series_zero_linear_term M τ) fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def twisted_theta_function (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ) (z : Fin g → ℂ) :
    derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ :=
  Sum.elim (fun c => ε c * theta_series_zero_linear_term M τ (σ c)) fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)

def left_weight (g M : ℕ) : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℕ :=
  Sum.elim (fun _ => 1) fun _ => 0

def right_weight (g M : ℕ) : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

def bidegree {R : Type} [CommSemiring R]
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) R) (d e : ℕ) : Prop :=
  P.IsWeightedHomogeneous (left_weight g M) d ∧
    P.IsWeightedHomogeneous (right_weight g M) e

def functional_equation_condition (M : ℕ) (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M)
    (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ z : Fin g → ℂ,
    eval (theta_function_gaussian_theta_transformations_2 M τ z) B * extended_jacobian_determinant M τ z I =
      (2 * Real.pi * Complex.I) ^ g * eval (theta_function_gaussian_theta_transformations_2 M τ z) A * theta_series_zero_linear_term M τ b ^ 2 *
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I none) ^ (g + 1)

def eval_sum_elim_substitution {L : Type} [Field L] (y : derivation_rank_kernel_structure g M → L)
    (P : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) L) :
    MvPolynomial (derivation_rank_kernel_structure g M) L :=
  aeval (Sum.elim (fun c => MvPolynomial.C (y c)) X) P

def existence_of_bounded_degree_pair : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M),
      theta_series_zero_linear_term M τ b ≠ 0 → (∃ z, extended_jacobian_determinant M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) (d e : ℕ),
        bidegree A d e ∧ bidegree B d e ∧ functional_equation_condition M I b A B ∧
          ∃ z, eval (theta_function_gaussian_theta_transformations_2 M τ z) B ≠ 0 ∧ extended_jacobian_determinant M τ z I ≠ 0

def coefficient_restriction_property (g M : ℕ) : Prop :=
  0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M)
      (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) (d e : ℕ),
      bidegree A d e → bidegree B d e → functional_equation_condition M I b A B →
      ∀ z, eval (theta_function_gaussian_theta_transformations_2 M τ z) B ≠ 0 → extended_jacobian_determinant M τ z I ≠ 0 →
      ∃ A' B' : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ,
        (∀ m, A'.coeff m ∈ cyclotomic_subfield M) ∧ (∀ m, B'.coeff m ∈ cyclotomic_subfield M) ∧
        bidegree A' d e ∧ bidegree B' d e ∧ functional_equation_condition M I b A' B' ∧
          eval (theta_function_gaussian_theta_transformations_2 M τ z) B' ≠ 0

def existence_with_coefficient_restriction : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M),
      theta_series_zero_linear_term M τ b ≠ 0 → (∃ z, extended_jacobian_determinant M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ cyclotomic_subfield M) ∧ (∀ m, B.coeff m ∈ cyclotomic_subfield M) ∧
        bidegree A d e ∧ bidegree B d e ∧ functional_equation_condition M I b A B ∧
          ∃ z, eval (theta_function_gaussian_theta_transformations_2 M τ z) B ≠ 0 ∧ extended_jacobian_determinant M τ z I ≠ 0

def main_reduction_step_gaussian_theta_transformations : Prop :=
  existence_of_bounded_degree_pair → (∀ g M : ℕ, coefficient_restriction_property g M) → existence_with_coefficient_restriction

def automorphism_evaluation_identity (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (root_of_unity_gaussian_theta_transformations M 1) = root_of_unity_gaussian_theta_transformations M k →
    ∀ σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M, (∀ c, σ c = cone_element_scalar_mult hM k c) →
    ∀ (I : Option (Fin g) → derivation_rank_kernel_structure g M) (b : derivation_rank_kernel_structure g M)
      (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) ℂ),
      (∀ m, A.coeff m ∈ cyclotomic_subfield M) → (∀ m, B.coeff m ∈ cyclotomic_subfield M) →
      functional_equation_condition M I b A B →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ' → ∀ z : Fin g → ℂ,
        eval (twisted_theta_function M τ' σ (twisting_factor M k) z) (B.map (φ : ℂ →+* ℂ)) *
            ((∏ s, twisting_factor M k (I s)) * extended_jacobian_determinant M τ' z (σ ∘ I)) =
          (2 * Real.pi * Complex.I) ^ g *
            eval (twisted_theta_function M τ' σ (twisting_factor M k) z) (A.map (φ : ℂ →+* ℂ)) *
            (twisting_factor M k b * theta_series_zero_linear_term M τ' (σ b)) ^ 2 *
            (twisting_factor M k (I none) * theta_series_with_shift_gaussian_theta_transformations_3 M τ' z (σ (I none))) ^ (g + 1)

def jacobian_determinant_identity_gaussian_theta_transformations_3 : Prop :=
  ∀ (g : ℕ) (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ),
    (∀ s, DifferentiableAt ℂ (f s) z) → f none z ≠ 0 →
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => f (some j) w / f none w) z (Pi.single k 1)).det *
        f none z ^ (g + 1) =
      (Matrix.of fun s t : Option (Fin g) =>
        t.elim (f s z) fun k => fderiv ℂ (f s) z (Pi.single k 1)).det

def almost_everywhere_quotient_rule : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ),
    symmetric_positive_definite_complex_matrix τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε →
    ∀ P Q : MvPolynomial (derivation_rank_kernel_structure g M) L, ρ Q ≠ 0 →
      (∀ᵐ z, twisted_polynomial_eval s τ' σ ε Q z ≠ 0) ∧
      (∀ᵐ z, twisted_rational_eval s τ' σ ε ρ (ρ P / ρ Q) z =
        twisted_polynomial_eval s τ' σ ε P z / twisted_polynomial_eval s τ' σ ε Q z) ∧
      ∀ᵐ z, fderiv ℂ (twisted_rational_eval s τ' σ ε ρ (ρ P / ρ Q)) z =
        fderiv ℂ (fun w => twisted_polynomial_eval s τ' σ ε P w / twisted_polynomial_eval s τ' σ ε Q w) z

def ae_quotient_reduction : Prop := extended_ideal_properties → zero_set_of_analytic_nonzero_fn_is_null → almost_everywhere_quotient_rule

def nonvanishing_of_sigma_function_gaussian_theta_transformations_3 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → symmetric_positive_definite_complex_matrix τ →
    ∀ c : derivation_rank_kernel_structure g M, ∃ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z c ≠ 0

def transcendence_basis_coefficient_realization_gaussian_theta_transformations_2 : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (S : Finset K),
    IntermediateField.adjoin L (S : Set K) = ⊤ → ∀ (x : Fin g → K) (f : K),
      IsTranscendenceBasis L x → f ≠ 0 →
        ∃ m : transcendence_basis_data_gaussian_theta_transformations L K g, (∀ j, (m.coord j : K) = x j) ∧ (m.coeff : K) = f

def transcendence_basis_existence_from_ideal : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F), kernel_equals_evaluation_ideal L i τ M F ρ →
      ρ (X (zero_cocycle hM)) ≠ 0 →
      extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M ≤
        Ideal.map (MvPolynomial.map i) (extended_vanishing_ideal L i τ M) →
      ∀ I : Option (Fin g) → derivation_rank_kernel_structure g M, (∃ z, extended_jacobian_determinant M τ z I ≠ 0) →
        ∃ x : Fin g → intermediate_field_from_ratio hM ρ,
          (∀ j, (x j : F) = ρ (X (I (some j))) / ρ (X (I none))) ∧ IsTranscendenceBasis L x

def module_coefficient_realization_with_denominator : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : derivation_rank_kernel_structure g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (b : derivation_rank_kernel_structure g M)
    (A B : MvPolynomial (derivation_rank_kernel_structure g M) L) (e : ℕ) (x : Fin g → intermediate_field_from_ratio hM ρ),
    A.IsHomogeneous e → B.IsHomogeneous e → ρ A ≠ 0 → ρ B ≠ 0 → y b ≠ 0 →
    ρ (X (zero_cocycle hM)) ≠ 0 → IsTranscendenceBasis L x →
    ∃ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g,
      (∀ j, (m.coord j : intermediate_field_from_ratio hM ρ) = x j) ∧
      ((m.coeff : intermediate_field_from_ratio hM ρ) : F) = ρ B / (ρ A * algebraMap L F (y b ^ 2))

def module_realization_reduction : Prop := transcendence_basis_coefficient_realization_gaussian_theta_transformations_2 → module_coefficient_realization_with_denominator

def ae_constant_evaluation_identity : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : derivation_rank_kernel_structure g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    (b : derivation_rank_kernel_structure g M) (A B : MvPolynomial (derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M) L)
    (d e : ℕ) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ) (κ : ℂ),
    bidegree A d e → bidegree B d e → y b ≠ 0 → κ ≠ 0 →
    ρ (eval_sum_elim_substitution y A) ≠ 0 → ρ (X (I none)) ≠ 0 →
    (∀ j, ((m.coord j : intermediate_field_from_ratio hM ρ) : F) = ρ (X (I (some j))) / ρ (X (I none))) →
    ((m.coeff : intermediate_field_from_ratio hM ρ) : F) =
      ρ (eval_sum_elim_substitution y B) / (ρ (eval_sum_elim_substitution y A) * algebraMap L F (y b ^ 2)) →
    symmetric_positive_definite_complex_matrix τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε →
    (fun c => ε c * theta_series_zero_linear_term M τ' (σ c)) = κ • (s ∘ y) →
    (∀ z, eval (twisted_theta_function M τ' σ ε z) (B.map s) *
          ((∏ t, ε (I t)) * extended_jacobian_determinant M τ' z (σ ∘ I)) =
        (2 * Real.pi * Complex.I) ^ g * eval (twisted_theta_function M τ' σ ε z) (A.map s) *
          (ε b * theta_series_zero_linear_term M τ' (σ b)) ^ 2 *
          (ε (I none) * theta_series_with_shift_gaussian_theta_transformations_3 M τ' z (σ (I none))) ^ (g + 1)) →
    ∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def final_reduction_chain_gaussian_theta_transformations : Prop := almost_everywhere_quotient_rule → jacobian_determinant_identity_gaussian_theta_transformations_3 → extended_ideal_properties → ae_constant_evaluation_identity

def root_of_unity_in_embedding_range_gaussian_theta_transformations_3 : Prop :=
  ∀ (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (ζ : L), i ζ = root_of_unity_gaussian_theta_transformations M 1 →
    ∀ x ∈ cyclotomic_subfield M, x ∈ i.range

def main_theorem_statement_gaussian_theta_transformations_2 : Prop :=
  existence_with_coefficient_restriction → (∀ (g M : ℕ) (hM : 0 < M), automorphism_evaluation_identity g M hM) →
    module_coefficient_realization_with_denominator → ae_constant_evaluation_identity → transcendence_basis_existence_from_ideal → ideal_containment_for_large_multiples_gaussian_theta_transformations_3 →
    nonvanishing_of_sigma_function_gaussian_theta_transformations_3 → root_of_unity_in_embedding_range_gaussian_theta_transformations_3 → galois_embedding_factorization_gaussian_theta_transformations_3 → embedding_extension_exists_gaussian_theta_transformations_3 →
    divisibility_nonvanishing_prop → nonvanishing_on_divisible_level → norm_and_identity_conditions →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → twisted_period_function_convergence g M hM

end bounded_height_framework_2.gaussian_theta_transformations
