module
public import Proofs.gaussian_theta_kernel_transfer
public import Proofs.theta_ratio_transcendence
public import Proofs.bounded_real_part_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField Module MvPolynomial MeasureTheory

variable {g M : ℕ}

def galois_compatible_automorphism {L E E' : Type} [Field L] [Field E] [Field E'] [Algebra L E']
    (φ : E →+* E') (Γ : E' ≃+* E') : Prop :=
  (∀ x, Γ (φ x) = φ x) ∧ ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')

def specialized_polynomial_conditions {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) : Prop :=
  symmetric_positive_definite_complex_matrix τ ∧ (∀ c, ‖ε c‖ = 1) ∧ RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε ∧
    (∀ P ∈ RingHom.ker ρ, aeval (fun c => normalized_evaluation hM ρ c) P = 0) ∧
    kernel_span_condition ρ s τ σ ε ∧ injectivity_on_shifted_box hM ρ s τ σ ε

def extension_lift_property : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ γ : L ≃ₐ[K] L, ∃ Γ : E' ≃+* E', (∀ x, Γ (φ x) = φ x) ∧
      ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)

def fixed_points_in_range : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', (∀ Γ : E' ≃+* E', galois_compatible_automorphism (L := L) φ Γ → Γ e = e) →
      e ∈ Set.range φ

def eigenvalue_scalar_range : Prop :=
  ∀ (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ e : E', e ≠ 0 →
      (∀ Γ : E' ≃+* E', galois_compatible_automorphism (L := L) φ Γ → ∃ c : L,
        Γ e = algebraMap L E' c * e) →
      ∃ l : L, l ≠ 0 ∧ algebraMap L E' l * e ∈ Set.range φ

def galois_descent_chain : Prop :=
  extension_lift_property → fixed_points_in_range → eigenvalue_scalar_range

def coordinate_preservation_under_automorphism : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ m : transcendence_basis_data_gaussian_theta_transformations L E' g, ∃ n : transcendence_basis_data_gaussian_theta_transformations L E' g,
      (∀ j, (n.coord j : E') = Γ (m.coord j)) ∧ (n.coeff : E') = Γ m.coeff ∧
      ∀ s : L →+* ℂ, n.embedding_weight_integral s = m.embedding_weight_integral (s.comp (γ : L →+* L))

def vector_proportionality : Prop :=
  ∀ (g : ℕ) (L E : Type) [Field L] [CharZero L] [Field E] [Algebra L E] (m m' : transcendence_basis_data_gaussian_theta_transformations L E g),
    m.eval_2 ≠ 0 ∧ ∃ e : E, e ≠ 0 ∧ m.eval_2 = e • m'.eval_2

def scalar_relation_preservation : Prop :=
  ∀ (g : ℕ) (L E' : Type) [Field L] [Field E'] [Algebra L E'] (γ : L ≃+* L) (Γ : E' ≃+* E'),
    (∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) →
    ∀ (m m' n n' : transcendence_basis_data_gaussian_theta_transformations L E' g) (e : E'),
      (∀ j, (n.coord j : E') = Γ (m.coord j)) → (n.coeff : E') = Γ m.coeff →
      (∀ j, (n'.coord j : E') = Γ (m'.coord j)) → (n'.coeff : E') = Γ m'.coeff →
      m.eval_2 = e • m'.eval_2 → n.eval_2 = Γ e • n'.eval_2

def smul_vector_compatibility_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g) (c : L)
    (hc : c ≠ 0), (m.smul c hc).eval_2 = algebraMap L K c • m.eval_2

def nonempty_transfer_across_extension_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Field E]
    [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    Nonempty (transcendence_basis_data_gaussian_theta_transformations L E' g) → Nonempty (transcendence_basis_data_gaussian_theta_transformations K E g)

def number_field_descent_with_special_element : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ m m' : transcendence_basis_data_gaussian_theta_transformations L E' g, m.analytic_extension_into_cone → m'.analytic_extension_into_cone →
      ∃ a : L, a ≠ 0 ∧ m.eval_2 = algebraMap L E' a • m'.eval_2) →
    (∀ (m m' : transcendence_basis_data_gaussian_theta_transformations L E' g) (a : L), a ≠ 0 → m.eval_2 = algebraMap L E' a • m'.eval_2 →
      m'.analytic_extension_into_cone → m.analytic_extension_into_cone) →
    (∃ m₁ : transcendence_basis_data_gaussian_theta_transformations L E' g, m₁.analytic_extension_into_cone) → Nonempty (transcendence_basis_data_gaussian_theta_transformations K E g) →
    ∃ m : transcendence_basis_data_gaussian_theta_transformations K E g, m.analytic_extension_into_cone ∧ ∃ m' : transcendence_basis_data_gaussian_theta_transformations L E' g, m'.analytic_extension_into_cone ∧
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.embedding_weight_integral s = m.embedding_weight_integral (s.comp (algebraMap K L))

def morphism_lifting_height_conjunction : Prop :=
  morphism_lifting_property → eigenvalue_scalar_range → coordinate_preservation_under_automorphism → vector_proportionality → scalar_relation_preservation →
    number_field_descent_with_special_element

def height_scaling_by_field_degree : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : transcendence_basis_data_gaussian_theta_transformations K E g) (m' : transcendence_basis_data_gaussian_theta_transformations L E' g), m.analytic_extension_into_cone → m'.analytic_extension_into_cone →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      (∀ s : L →+* ℂ, m'.embedding_weight_integral s = m.embedding_weight_integral (s.comp (algebraMap K L))) →
      m'.adjusted_height = ((finrank K L : ℝ) : EReal) * m.adjusted_height

def height_scaling_by_field_degree_conjunction : Prop :=
  local_factor_scaling → sum_local_factor_scaling → embedding_sum_scaling_gaussian_theta_transformations →
    height_scaling_by_field_degree

def change_of_variables_height_bound : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g),
    specialized_polynomial_conditions hM ρ s τ σ ε → good_module_element hM m →
    ∃ (U : Set (Fin g → ℂ)) (X : (Fin g → ℂ) → Fin g → ℂ) (H : (Fin g → ℂ) → ℂ),
      IsOpen U ∧ volume (shifted_box_set τ M \ U) = 0 ∧ DifferentiableOn ℂ X U ∧
      DifferentiableOn ℂ H U ∧
      (∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = twisted_jacobian_determinant_eval hM m s τ σ ε u) ∧
      (∀ z : Fin g → ℂ,
        ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2 ≤
          ∑' u : {u // u ∈ U ∩ shifted_box_set τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2) ∧
      ∀ᵐ z : Fin g → ℂ,
        ∑' u : {u // u ∈ U ∩ shifted_box_set τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 ≤
          ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
            (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def change_of_variables_height_bound_conjunction : Prop :=
  lattice_cover_condition → periodicity_up_to_scalar_gaussian_theta_transformations → change_of_variables_height_bound

def constant_density_height_formula : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
    (ε : derivation_rank_kernel_structure g M → ℂ) (m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (c : ℂ),
    specialized_polynomial_conditions hM ρ s τ σ ε → ρ (X (zero_cocycle hM)) ≠ 0 →
    (∀ᵐ z, twisted_jacobian_determinant_eval hM m s τ σ ε z = c) →
    m.embedding_weight_integral s = (‖c‖₊ : ENNReal) ^ 2 * volume (shifted_box_set τ M)

def constant_density_height_formula_conjunction : Prop :=
  finite_measure_condition → change_of_variables_bound → change_of_variables_height_bound → module_element_extension →
    archimedean_val_equality_from_ring_and_data → constant_density_height_formula

def kernel_element_aeval_vanishing : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
    symmetric_positive_definite_complex_matrix τ → kernel_equals_evaluation_ideal L i τ M F ρ →
    ∀ P ∈ RingHom.ker ρ, aeval (fun c => normalized_evaluation hM ρ c) P = 0

def kernel_vanishing_conjunction : Prop :=
  homogeneous_component_in_ideal_gaussian_theta_transformations_2 → zero_monomial_not_in_ideal_gaussian_theta_transformations_4 → kernel_element_aeval_vanishing

def existence_of_diagonalizing_transform : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ s : L →+* ℂ,
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
            (ε : derivation_rank_kernel_structure g M → ℂ), specialized_polynomial_conditions hM ρ s τ' σ ε

def scalar_multiple_preserves_height_condition : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ (m m' : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (a : L),
          a ≠ 0 → m.eval_2 = algebraMap L (intermediate_field_from_ratio hM ρ) a • m'.eval_2 → m'.analytic_extension_into_cone →
          m.analytic_extension_into_cone

def scalar_preservation_height_conjunction : Prop :=
  existence_of_diagonalizing_transform → multiplicativity_of → kernel_determines_evaluation → nondegenerate_implies_constant →
    zero_monomial_not_in_ideal_gaussian_theta_transformations_4 → constant_density_height_formula → scalar_multiple_preserves_height_condition

def height_equality_from_proportionality : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m m' : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g,
          m'.analytic_extension_into_cone → m.same_exterior_form m' → ∀ s : L →+* ℂ, m.embedding_weight_integral s = m'.embedding_weight_integral s

def height_equality_from_proportionality_conjunction : Prop :=
  existence_of_diagonalizing_transform → multiplicativity_of → kernel_determines_evaluation → nondegenerate_implies_constant →
    zero_monomial_not_in_ideal_gaussian_theta_transformations_4 → constant_density_height_formula → height_equality_from_proportionality

def proportionality_of_height_satisfying_vectors : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m m' : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g,
          m.analytic_extension_into_cone → m'.analytic_extension_into_cone →
          ∃ a : L, a ≠ 0 ∧ m.eval_2 = algebraMap L (intermediate_field_from_ratio hM ρ) a • m'.eval_2

def conjunction_of_proportionality_prerequisites : Prop :=
  lattice_proportionality_from_constant → (∀ g, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    twisted_period_function_convergence g M hM) → main_existence_statement_gaussian_theta_transformations_4 → norm_and_identity_conditions → period_matrix_identity_simplification_gaussian_theta_transformations_2 →
    proportionality_of_height_satisfying_vectors

def uniqueness_of_height_under_specialization : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ideal_base_change_property L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∀ m m' : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g,
          m.analytic_extension_into_cone → m'.analytic_extension_into_cone → m.adjusted_height = m'.adjusted_height

def main_implication_chain_gaussian_theta_transformations_4 : Prop :=
  proportionality_of_height_satisfying_vectors → uniform_bound_and_finite_support → nonvanishing_gradient_proposition_gaussian_theta_transformations_2 → smul_finite_val_shift → height_equality_from_proportionality →
    smul_vector_compatibility_gaussian_theta_transformations_2 → equivalence_implies_finite_val_equality → smul_archimedean_val_scaling → uniqueness_of_height_under_specialization

def existence_of_bounded_height_element : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : proper_integral_group_scheme K),
    A.is_abelian_variety → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.galois_triviality_on_torsion w) → ∃ m : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim, m.analytic_extension_into_cone ∧
      ∃ h : ℝ, m.adjusted_height = (h : EReal)

def uniqueness_of_height_for_abelian_variety : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : proper_integral_group_scheme K),
    A.is_abelian_variety → ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)),
    (∀ w ∉ S, A.galois_triviality_on_torsion w) → ∀ m m' : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim,
      m.analytic_extension_into_cone → m'.analytic_extension_into_cone → m.adjusted_height = m'.adjusted_height

end bounded_height_framework_2.gaussian_theta_transformations
