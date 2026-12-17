module
public import Proofs.gaussian_theta_transformations_8
public import Proofs.integral_criterion_algebra_homs
public import Proofs.symplectic_theta_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

def fourier_approximation_existence_gaussian_theta_transformations_3 : Prop :=
  ∀ g M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧
    ∃ Φ : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ →ₗ[ℂ] ((upper_triangle_indices g → ℤ) → ℂ),
      (∀ G T, Φ G T ≠ 0 → ∀ x : Fin g → ℝ, 0 ≤ ∑ p : upper_triangle_indices g, (T p : ℝ) * x p.1.1 * x p.1.2) ∧
      (∀ G (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
        HasSum (fun T : upper_triangle_indices g → ℤ =>
            Φ G T * exp (2 * Real.pi * I * (∑ p : upper_triangle_indices g, (T p : ℂ) * τ p.1.1 p.1.2) / L))
          (aeval (combined_theta_on_sum_type M τ) G)) ∧
      (∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T)) ∧
      ∀ G, (∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (combined_theta_on_sum_type M τ) G = 0) → Φ G = 0

def vanishing_ideal_span_property : Prop :=
  ∀ g M : ℕ, 0 < M → ∀ G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ,
    (∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (combined_theta_on_sum_type M τ) G = 0) →
      G ∈ Submodule.span ℂ {G' | (∀ τ, symmetric_positive_definite_complex_matrix τ → aeval (combined_theta_on_sum_type M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}

def weighted_homogeneous_independence_bound_gaussian_theta_transformations_3 : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    ∀ s : Finset (MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (multiplicity_on_sum_type g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ} =>
        aeval (combined_theta_on_sum_type M τ.1) G.1) →
      (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def frame_nonvanishing_property_gaussian_theta_transformations_3 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ h : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ,
      (∃ τ, symmetric_positive_definite_complex_matrix τ ∧ eval (combined_theta_on_sum_type M τ) h ≠ 0) ∧
      ∀ x : derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ,
          (∀ τ, symmetric_positive_definite_complex_matrix τ → eval (combined_theta_on_sum_type M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, symmetric_positive_definite_complex_matrix τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * theta_series_zero_linear_term M τ c)
            (fun f => s ^ dimension_formula_g g * extended_frame_determinant M τ f)

namespace extended_evaluation_vanishing_ideal

variable {g M : ℕ} {ε : Type}

def evaluation_kernel_ideal_extended_evaluation_vanishing_ideal {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ}) => F s τ.1)

def extended_evaluation_map_extended_evaluation_vanishing_ideal (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => theta_series_zero_linear_term M τ c) (Sum.elim (fun f τ => extended_frame_determinant M τ f) E)

def extended_weight_function_extended_evaluation_vanishing_ideal (g M : ℕ) (epsilon_fn : ε → ℕ) : derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => dimension_formula_g g) epsilon_fn)

abbrev extended_vanishing_ideal (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  evaluation_kernel_ideal_extended_evaluation_vanishing_ideal (extended_evaluation_map_extended_evaluation_vanishing_ideal M E)

abbrev extended_coordinate_ring (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ extended_vanishing_ideal M E

def extended_ideal_properties (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (epsilon_fn : ε → ℕ) : Prop :=
  ∃ _ : (extended_vanishing_ideal M E).IsPrime,
    (∀ P ∈ extended_vanishing_ideal M E, ∀ m,
      weightedHomogeneousComponent (extended_weight_function_extended_evaluation_vanishing_ideal g M epsilon_fn) m P ∈ extended_vanishing_ideal M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ extended_vanishing_ideal M E) ∧
    (∀ s, ContinuousOn (extended_evaluation_map_extended_evaluation_vanishing_ideal M E s) {τ | symmetric_positive_definite_complex_matrix τ}) ∧
    (∀ Q ∉ extended_vanishing_ideal M E, ∀ τ, symmetric_positive_definite_complex_matrix τ →
      τ ∈ closure {τ' | symmetric_positive_definite_complex_matrix τ' ∧ aeval (fun s => extended_evaluation_map_extended_evaluation_vanishing_ideal M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ extended_vanishing_ideal M E →
      IsIntegral (extended_coordinate_ring M E)
        (algebraMap (extended_coordinate_ring M E) (FractionRing (extended_coordinate_ring M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (extended_coordinate_ring M E) (FractionRing (extended_coordinate_ring M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | symmetric_positive_definite_complex_matrix τ} ∧ ∀ τ, symmetric_positive_definite_complex_matrix τ →
        aeval (fun s => extended_evaluation_map_extended_evaluation_vanishing_ideal M E s τ) Q * v τ =
          aeval (fun s => extended_evaluation_map_extended_evaluation_vanishing_ideal M E s τ) P

def frame_integral_dependence : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (derivation_rank_kernel_structure g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (dimension_formula_g g * (q.natDegree - i))) ∧
      ∀ τ, symmetric_positive_definite_complex_matrix τ →
        (q.map (aeval (R := ℚ) (theta_series_zero_linear_term M τ)).toRingHom).eval (extended_frame_determinant M τ f) = 0

def base_ideal_properties_consequence : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    extended_ideal_properties g M (ε := Empty) Empty.elim Empty.elim

end extended_evaluation_vanishing_ideal

open extended_evaluation_vanishing_ideal

def fourier_implies_span_implication : Prop := fourier_approximation_existence_gaussian_theta_transformations_3 → vanishing_ideal_span_property

def main_implication_chain_gaussian_theta_transformations_13 : Prop :=
  fourier_approximation_existence_gaussian_theta_transformations_3 → theta_frame_transform_under_symplectic_gaussian_theta_transformations_3 → symplectic_action_well_definedness → symplectic_uniform_bound_property →
    polynomial_gaussian_summability_bound_gaussian_theta_transformations_3 → theta_series_special_values_gaussian_theta_transformations_3 → weighted_homogeneous_independence_bound_gaussian_theta_transformations_3

def weighted_homogeneous_bound_implies_nonzero_ideal_element : Prop := weighted_homogeneous_independence_bound_gaussian_theta_transformations_3 → nonzero_polynomial_in_ideal

def nine_step_implication_chain_for_analytic_integrality : Prop :=
  theta_frame_growth_bound → frame_nonvanishing_property_gaussian_theta_transformations_3 → analytic_criterion_for_integrality_gaussian_theta_transformations_2 → weighted_homogeneous_components_vanish → vanishing_ideal_span_property →
    analytic_identity_on_upper_half_plane → frame_function_analyticity → polynomial_combination_analyticity → frame_integral_dependence

def seven_step_implication_chain_for_frame_dependence : Prop :=
  frame_integral_dependence → weighted_homogeneous_components_vanish → analytic_identity_on_upper_half_plane → frame_function_analyticity →
    polynomial_combination_analyticity → division_of_analytic_functions → base_ideal_properties_consequence

end bounded_height_framework_2.gaussian_theta_transformations
