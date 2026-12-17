module
public import Proofs.height_bound_extension_compat
public import Proofs.kahler_differential_integrality
public import Proofs.proper_integral_group_scheme

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial IsDedekindDomain NumberField MeasureTheory

variable {g M : ℕ}

def shifted_box_set (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) : Set (Fin g → ℂ) :=
  {z | ∃ p q : Fin g → ℝ, (∀ j, p j ∈ Set.Ico 0 r ∧ q j ∈ Set.Ico 0 r) ∧
    z = (fun j => (p j : ℂ)) + Matrix.mulVec τ fun j => (q j : ℂ)}

def scaled_integer_combination (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (fun j => (M : ℂ) * p j) + Matrix.mulVec τ fun j => (M : ℂ) * q j

def injectivity_on_shifted_box {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) : Prop :=
  ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧ ∀ z ∈ shifted_box_set τ' M \ Z, ∀ z' ∈ shifted_box_set τ' M \ Z,
    z ≠ z' → ∃ c, twisted_rational_eval s τ' σ ε ρ (ρ (X c) / ρ (X (zero_cocycle hM))) z ≠
      twisted_rational_eval s τ' σ ε ρ (ρ (X c) / ρ (X (zero_cocycle hM))) z'

def exterior_power_integral_condition {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (y : derivation_rank_kernel_structure g M → L)
    (m₀ : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (N₁ : ℕ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L' K']
    [Algebra (intermediate_field_from_ratio hM ρ) K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L (intermediate_field_from_ratio hM ρ) K'] (b : derivation_rank_kernel_structure g M)
    (a : Fin (g + 1) → derivation_rank_kernel_structure g M → L') (β : K'),
    y b ≠ 0 → sum_over_coefficient_times_generator hM ρ (a 0) ≠ (0 : K') → m₀.canonical_kahler_generator L' K' ≠ 0 →
    exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K'
        (sum_over_coefficient_times_generator hM ρ (a j.succ) / sum_over_coefficient_times_generator hM ρ (a 0))) =
      β • (algebraMap L K' (y b ^ 2) • m₀.canonical_kahler_generator L' K') →
    IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun wronskian_2x2 : Fin (g + 1) × derivation_rank_kernel_structure g M => algebraMap L' K' (a wronskian_2x2.1 wronskian_2x2.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) /
          sum_over_coefficient_times_generator hM ρ (a 0))))
      ((N₁ : K') * β)

def algebraic_independence_finite_rank {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (δ : ℕ) : Prop :=
  ∀ (L'' : Type) [Field L''] [Algebra L L''] (K'' : Type) [Field K''] [Algebra L'' K'']
    [Algebra (intermediate_field_from_ratio hM ρ) K''] [Algebra L K''] [IsScalarTower L L'' K'']
    [IsScalarTower L (intermediate_field_from_ratio hM ρ) K''] (a : Fin (g + 1) → derivation_rank_kernel_structure g M → L''),
    IntermediateField.adjoin L'' (Set.range (algebraMap (intermediate_field_from_ratio hM ρ) K'')) = ⊤ →
    AlgebraicIndependent L'' (fun j : Fin g =>
      sum_over_coefficient_times_generator hM ρ (a j.succ) / sum_over_coefficient_times_generator hM ρ (a 0) : Fin g → K'') →
    FiniteDimensional (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (sum_over_coefficient_times_generator hM ρ (a j.succ) / sum_over_coefficient_times_generator hM ρ (a 0) : K''))) K'' ∧
      Module.finrank (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (sum_over_coefficient_times_generator hM ρ (a j.succ) / sum_over_coefficient_times_generator hM ρ (a 0) : K''))) K'' ≤ δ

def periodicity_and_measure_condition {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (y : derivation_rank_kernel_structure g M → L)
    (N₁ : ℕ) : Prop :=
  ∃ m₀ : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, exterior_power_integral_condition hM ρ y m₀ N₁ ∧
    ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
      (ε : derivation_rank_kernel_structure g M → ℂ) (κ : ℂ), symmetric_positive_definite_complex_matrix τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
      RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε ∧
      (fun c => ε c * theta_series_zero_linear_term M τ' (σ c)) = κ • (s ∘ y) ∧
      ∀ᵐ z, twisted_jacobian_determinant_eval hM m₀ s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def field_extension_degree_bound_gaussian_theta_transformations (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        ideal_base_change_property L i τ M →
        ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra L L₁) (i₁ : L₁ →+* ℂ),
          i₁.comp (algebraMap L L₁) = i ∧ Module.finrank L L₁ ≤ 4 ∧
          ∀ (F₁ : Type) [Field F₁] [Algebra L₁ F₁]
            (ρ₁ : MvPolynomial (derivation_rank_kernel_structure g M) L₁ →ₐ[L₁] F₁), kernel_equals_evaluation_ideal L₁ i₁ τ M F₁ ρ₁ →
            periodicity_and_measure_condition hM ρ₁ (algebraMap L L₁ ∘ y) N₁

def lower_bound_on_supremum (g M : ℕ) (b₀ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    b₀ ≤ (⨆ c, ‖theta_series_zero_linear_term M τ c‖) ^ 4 * (τ.map Complex.im).det

def range_membership_from_ae_constancy (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ), symmetric_positive_definite_complex_matrix τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε →
          ∀ k : intermediate_field_from_ratio hM ρ, (∃ c : ℂ, ∀ᵐ z, twisted_rational_eval s τ' σ ε ρ (k : F) z = c) →
            k ∈ Set.range (algebraMap L (intermediate_field_from_ratio hM ρ))

def algebraic_independence_rank_property (g M : ℕ) (hM : 0 < M) (δ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → algebraic_independence_finite_rank hM ρ δ

def injectivity_property_holds (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ), symmetric_positive_definite_complex_matrix τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε → injectivity_on_shifted_box hM ρ s τ' σ ε

def main_existence_statement_gaussian_theta_transformations_4 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N₁ δ : ℕ) (b₀ : ℝ), 0 < N₁ ∧ 0 < b₀ ∧ field_extension_degree_bound_gaussian_theta_transformations g M hM N₁ ∧
      lower_bound_on_supremum g M b₀ ∧ range_membership_from_ae_constancy g M hM ∧
      algebraic_independence_rank_property g M hM δ ∧ injectivity_property_holds g M hM

def kernel_determines_evaluation : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ),
    symmetric_positive_definite_complex_matrix τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε →
    ∀ a : L, ∀ᵐ z, twisted_rational_eval s τ' σ ε ρ (algebraMap L F a) z = s a

def multiplicativity_of : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ)
    (m m' : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (e : intermediate_field_from_ratio hM ρ),
    symmetric_positive_definite_complex_matrix τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε →
    transcendence_basis_data_gaussian_theta_transformations.eval_2 m = e • transcendence_basis_data_gaussian_theta_transformations.eval_2 m' →
    ∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ ε z =
      twisted_rational_eval s τ' σ ε ρ (e : F) z * twisted_jacobian_determinant_eval hM m' s τ' σ ε z

def constant_function_bound : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (c : ℂ),
    symmetric_positive_definite_complex_matrix τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε →
    injectivity_on_shifted_box hM ρ s τ' σ ε → (∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ ε z = c) →
    ENNReal.ofReal (τ'.map Complex.im).det * (‖c‖₊ : ENNReal) ^ 2 ≤ m.embedding_weight_integral s

def nondegenerate_implies_constant : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g),
    symmetric_positive_definite_complex_matrix τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε →
    injectivity_on_shifted_box hM ρ s τ' σ ε → m.analytic_extension_into_cone → ∃ c : ℂ, ∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ ε z = c

def holomorphic_division_lemma_gaussian_theta_transformations : Prop :=
  ∀ (g : ℕ) (P Q : (Fin g → ℂ) → ℂ), Differentiable ℂ P → Differentiable ℂ Q → (∀ᵐ z, Q z ≠ 0) →
    (∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤) →
    ∃ H : (Fin g → ℂ) → ℂ, Differentiable ℂ H ∧ ∀ z, P z = H z * Q z

def meromorphic_representation_with_periodicity_gaussian_theta_transformations_2 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ)
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g),
    symmetric_positive_definite_complex_matrix τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε →
    injectivity_on_shifted_box hM ρ s τ' σ ε → m.analytic_extension_into_cone →
    ∃ P Q : (Fin g → ℂ) → ℂ, Differentiable ℂ P ∧ Differentiable ℂ Q ∧ (∀ᵐ z, Q z ≠ 0) ∧
      (∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ' σ ε z = P z / Q z) ∧
      (∀ p q, ∀ᵐ z, P (z + scaled_integer_combination τ' M p q) * Q z =
        P z * Q (z + scaled_integer_combination τ' M p q)) ∧
      ∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤

def analytic_chain_to_constant : Prop :=
  holomorphic_division_lemma_gaussian_theta_transformations → meromorphic_representation_with_periodicity_gaussian_theta_transformations_2 → nondegenerate_implies_constant

def lattice_proportionality_from_constant : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ)
    (m m₀ : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (c₀ : ℂ),
    symmetric_positive_definite_complex_matrix τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε →
    injectivity_on_shifted_box hM ρ s τ' σ ε →
    (∀ k : intermediate_field_from_ratio hM ρ, (∃ c : ℂ, ∀ᵐ z, twisted_rational_eval s τ' σ ε ρ (k : F) z = c) →
      k ∈ Set.range (algebraMap L (intermediate_field_from_ratio hM ρ))) →
    c₀ ≠ 0 → (∀ᵐ z, twisted_jacobian_determinant_eval hM m₀ s τ' σ ε z = c₀) → m.analytic_extension_into_cone →
    ∃ a : L, a ≠ 0 ∧ transcendence_basis_data_gaussian_theta_transformations.eval_2 m = algebraMap L (intermediate_field_from_ratio hM ρ) a • transcendence_basis_data_gaussian_theta_transformations.eval_2 m₀

def algebraic_chain_to_proportionality : Prop :=
  multiplicativity_of → nondegenerate_implies_constant → lattice_proportionality_from_constant

def log_inequality_from_height_bound : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (y : derivation_rank_kernel_structure g M → L) (a : L) (κ : ℂ) (b₀ : ℝ)
    (A : ENNReal), a ≠ 0 → 0 < b₀ → (∀ c, ‖ε c‖ = 1) →
    (fun c => ε c * theta_series_zero_linear_term M τ' (σ c)) = κ • (s ∘ y) →
    b₀ ≤ (⨆ c, ‖theta_series_zero_linear_term M τ' c‖) ^ 4 * (τ'.map Complex.im).det → A ≠ ⊤ →
    ENNReal.ofReal (τ'.map Complex.im).det *
        (‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖₊ : ENNReal) ^ 2 ≤ A →
    Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) ≤
      (1 / 2 : ℝ) * Real.log A.toReal

def scalar_compat_under_base_change : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m m₀ : transcendence_basis_data_gaussian_theta_transformations L K g)
    (a : L) (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L L' K'] [IsScalarTower L K K'],
    transcendence_basis_data_gaussian_theta_transformations.eval_2 m = algebraMap L K a • transcendence_basis_data_gaussian_theta_transformations.eval_2 m₀ →
    m.canonical_kahler_generator L' K' = algebraMap L K' a • m₀.canonical_kahler_generator L' K'

def valuation_subring_integrality : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : derivation_rank_kernel_structure g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (m m₀ : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (a : L) (N₁ δ : ℕ),
    ρ (X (zero_cocycle hM)) ≠ 0 → y ≠ 0 → a ≠ 0 → 0 < N₁ → exterior_power_integral_condition hM ρ y m₀ N₁ →
    algebraic_independence_finite_rank hM ρ δ →
    transcendence_basis_data_gaussian_theta_transformations.eval_2 m = algebraMap L (intermediate_field_from_ratio hM ρ) a • transcendence_basis_data_gaussian_theta_transformations.eval_2 m₀ →
    ∀ (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
      (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (intermediate_field_from_ratio hM ρ) K']
      [IsScalarTower L L' K'] [IsScalarTower L (intermediate_field_from_ratio hM ρ) K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap
        (IsScalarTower.toAlgHom L (intermediate_field_from_ratio hM ρ) K') (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap (intermediate_field_from_ratio hM ρ) K')) = ⊤ →
      compatible_valuations w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        (m.height_value_set w w' O).Nonempty ∧ ∀ t ∈ m.height_value_set w w' O,
          Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
            Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t

def main_height_bound_theorem_gaussian_theta_transformations_2 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → periodicity_and_measure_condition hM ρ y N₁ →
        ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          ∃ a : L, a ≠ 0 ∧
            (∀ w : HeightOneSpectrum (𝓞 L),
              ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.global_height_at_place w) ∧
            ∀ s : L →+* ℂ,
              ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.embedding_weight_integral s)

def base_change_chain_to_finite_place : Prop :=
  valuation_subring_extension_property_gaussian_theta_transformations → transcendence_basis_extension_property_gaussian_theta_transformations → kahler_differential_integrality_bound → height_compatibility_under_extension_gaussian_theta_transformations_2 → scalar_compat_under_base_change →
    valuation_subring_integrality

def base_change_lift_of_conditions : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (i₁ : L₁ →+* ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
    symmetric_positive_definite_complex_matrix τ → i₁.comp (algebraMap L L₁) = i → kernel_equals_evaluation_ideal L i τ M F ρ →
    ideal_base_change_property L i τ M →
    (∀ k : intermediate_field_from_ratio hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (intermediate_field_from_ratio hM ρ))) →
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra L₁ F₁)
      (ρ₁ : MvPolynomial (derivation_rank_kernel_structure g M) L₁ →ₐ[L₁] F₁)
      (φ : intermediate_field_from_ratio hM ρ →+* intermediate_field_from_ratio hM ρ₁),
      kernel_equals_evaluation_ideal L₁ i₁ τ M F₁ ρ₁ ∧ ideal_base_change_property L₁ i₁ τ M ∧
        commuting_square_compatible (algebraMap L L₁) (algebraMap L (intermediate_field_from_ratio hM ρ))
          (algebraMap L₁ (intermediate_field_from_ratio hM ρ₁)) φ

def log_height_scaling_frame_height_scaling : Prop :=
  ∀ (L L₁ : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁] (ι : Type)
    [Fintype ι] (y : ι → L),
    Height.logHeight (algebraMap L L₁ ∘ y) = Module.finrank L L₁ * Height.logHeight y

end bounded_height_framework_2.gaussian_theta_transformations
