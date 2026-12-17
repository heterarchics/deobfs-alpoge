module
public import Proofs.gaussian_theta_galois_equivariance

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def twisted_eval_gaussian_theta_transformations (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ) (z : Fin g → ℂ) :
    derivation_rank_kernel_structure g M → ℂ :=
  fun c => ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c)

def kernel_span_condition {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) : Prop :=
  ∀ p : derivation_rank_kernel_structure g M → ℂ, p ≠ 0 → (∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0) →
    ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ p = κ • twisted_eval_gaussian_theta_transformations M τ σ ε z

def good_module_element {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}
    (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) : Prop :=
  (∀ c, normalized_evaluation hM ρ c ∈ m.ring) ∧
    ∀ r ∈ m.ring, ∃ (d : ℕ) (A B : MvPolynomial (derivation_rank_kernel_structure g M) L), A.IsHomogeneous d ∧
      B.IsHomogeneous d ∧ ρ B ≠ 0 ∧ ((r : intermediate_field_from_ratio hM ρ) : F) = ρ A / ρ B ∧
      ∃ β ∈ m.ring, ((β : intermediate_field_from_ratio hM ρ) : F) = ρ (X (zero_cocycle hM)) ^ d / ρ B

def finite_measure_condition : Prop :=
  ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ), symmetric_positive_definite_complex_matrix τ →
    MeasurableSet (shifted_box_set τ r) ∧ volume (shifted_box_set τ r) < ⊤

def lattice_cover_condition : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → symmetric_positive_definite_complex_matrix τ → ∀ u : Fin g → ℂ,
    ∃ p q : Fin g → ℤ, u + scaled_integer_combination τ M p q ∈ shifted_box_set τ M

def periodicity_up_to_scalar_gaussian_theta_transformations : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ), 0 < M → symmetric_positive_definite_complex_matrix τ → ∀ (u : Fin g → ℂ) (p q : Fin g → ℤ),
    ∃ e : ℂ, e ≠ 0 ∧ twisted_eval_gaussian_theta_transformations M τ σ ε (u + scaled_integer_combination τ M p q) =
      e • twisted_eval_gaussian_theta_transformations M τ σ ε u

def change_of_variables_bound : Prop :=
  ∀ (g : ℕ) (U A : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
    IsOpen U → MeasurableSet A → DifferentiableOn ℂ X U → ContinuousOn H U →
    ∫⁻ z, ∑' u : {u // u ∈ U ∩ A ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
      ∫⁻ u in U ∩ A, (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 * (‖H u‖₊ : ENNReal) ^ 2

def transfer_equivalence : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ), (∀ a, φ (i a) = s a) →
    (∀ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      (∀ z, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0) ↔
        ∀ z, eval (twisted_eval_gaussian_theta_transformations M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    extended_vanishing_ideal L i τ M = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε ∧
      ∀ (y : derivation_rank_kernel_structure g M → L) (infinite_place_coefficient_data κ₁ : ℂ), theta_series_zero_linear_term M τ = infinite_place_coefficient_data • (i ∘ y) →
        (fun c => ε c * theta_series_zero_linear_term M τ' (σ c)) = κ₁ • (φ ∘ theta_series_zero_linear_term M τ) →
        (fun c => ε c * theta_series_zero_linear_term M τ' (σ c)) = (κ₁ * φ infinite_place_coefficient_data) • (s ∘ y)

def main_implication_gaussian_theta_transformations_3 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i s : L →+* ℂ) (φ : ℂ ≃+* ℂ)
    (τ τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ), (∀ c, ε c ≠ 0) → (∀ a, φ (i a) = s a) →
    ideal_base_change_property L i τ M →
    (∀ P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ,
      (∀ z, eval (fun c => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) P = 0) ↔
        ∀ z, eval (twisted_eval_gaussian_theta_transformations M τ' σ ε z) (P.map (φ : ℂ →+* ℂ)) = 0) →
    (∀ p : derivation_rank_kernel_structure g M → ℂ, p ≠ 0 →
      (∀ P ∈ extended_vanishing_ideal ℂ (RingHom.id ℂ) τ' M, eval p P = 0) →
        ∃ (z : Fin g → ℂ) (κ : ℂ), κ ≠ 0 ∧ ∀ c, p c = κ * theta_series_with_shift_gaussian_theta_transformations_3 M τ' z c) →
    ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
      kernel_equals_evaluation_ideal L i τ M F ρ → kernel_span_condition ρ s τ' σ ε

def nonvanishing_scalar : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (v : derivation_rank_kernel_structure g M → ℂ) (κ : ℂ) (b₀ : ℝ), 0 < b₀ →
    (∀ c, ‖ε c‖ = 1) → b₀ ≤ (⨆ c, ‖theta_series_zero_linear_term M τ c‖) ^ 4 * (τ.map Complex.im).det →
    (fun c => ε c * theta_series_zero_linear_term M τ (σ c)) = κ • v → κ ≠ 0

def module_element_extension : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F), ρ (X (zero_cocycle hM)) ≠ 0 →
    ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g,
      ∃ m' : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.ring ≤ m'.ring ∧
        (∀ j, (m.coord j : intermediate_field_from_ratio hM ρ) = m'.coord j) ∧
        (m.coeff : intermediate_field_from_ratio hM ρ) = m'.coeff ∧ good_module_element hM m'

def fiber_counting_bound_gaussian_theta_transformations : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g),
    symmetric_positive_definite_complex_matrix τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    kernel_span_condition ρ s τ σ ε → good_module_element hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ DifferentiableOn ℂ X U ∧ DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = twisted_jacobian_determinant_eval hM m s τ σ ε u) ∧
      ∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ shifted_box_set τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2

def lattice_cover_to_fiber_bound_implication : Prop :=
  lattice_cover_condition → periodicity_up_to_scalar_gaussian_theta_transformations → fiber_counting_bound_gaussian_theta_transformations

def measure_bound_inequality : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (c : ℂ),
    symmetric_positive_definite_complex_matrix τ → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε →
    (∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ) →
    kernel_span_condition ρ s τ σ ε → good_module_element hM m →
    (∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ σ ε z = c) →
    m.embedding_weight_integral s ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (shifted_box_set τ M)

def triple_implication_to_measure_bound : Prop :=
  finite_measure_condition → change_of_variables_bound → fiber_counting_bound_gaussian_theta_transformations → measure_bound_inequality

def existence_nonzero_degree_zero : Prop :=
  ∀ (M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure 0 M) L →ₐ[L] F), ρ (X (zero_cocycle hM)) ≠ 0 →
    ∃ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) 0, m.analytic_extension_into_cone

def existence_module_element_divisibility : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∃ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone

def existence_module_element_real_valued : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∃ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g,
          m.analytic_extension_into_cone ∧ ∃ h : ℝ, m.adjusted_height = (h : EReal)

end bounded_height_framework_2.gaussian_theta_transformations
