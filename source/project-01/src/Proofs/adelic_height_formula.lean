module
public import Proofs.transcendence_basis_exterior

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain MvPolynomial MeasureTheory

def sum_log_embeddings_equals_log_norm : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    ∑ s : L →+* ℂ, Real.log ‖s c‖ = Real.log |(Algebra.norm ℚ c : ℝ)|

def product_formula_for_nonzero_element_gaussian_theta_transformations : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
        (valuation_log_gaussian_theta_transformations w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)).Finite ∧
      ∑ᶠ w : HeightOneSpectrum (𝓞 L), (valuation_log_gaussian_theta_transformations w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal) =
        Real.log |(Algebra.norm ℚ c : ℝ)|

def smul_archimedean_val_scaling : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g) (c : L)
    (hc : c ≠ 0) (s : L →+* ℂ), (m.smul c hc).embedding_weight_integral s = (‖s c‖₊ : ENNReal) ^ 2 * m.embedding_weight_integral s

def smul_finite_val_scaling : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (c : L) (hc : c ≠ 0) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L K K'],
    (m.smul c hc).canonical_kahler_generator L' K' = algebraMap L K' c • m.canonical_kahler_generator L' K'

def equivalence_implies_finite_val_equality : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m m' : transcendence_basis_data_gaussian_theta_transformations L K g), m.same_exterior_form m' →
    ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K']
      [IsScalarTower L L' K'] [IsScalarTower L K K'], m.canonical_kahler_generator L' K' = m'.canonical_kahler_generator L' K'

def smul_finite_val_shift : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (c : L) (hc : c ≠ 0) (w : HeightOneSpectrum (𝓞 L)),
    (m.smul c hc).global_height_at_place w =
      m.global_height_at_place w + ((-((valuation_log_gaussian_theta_transformations w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) : ℝ) : EReal)

def adelic_degree_formula : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g),
    m.analytic_extension_into_cone → (Function.support m.global_height_at_place).Finite → (∀ w, m.global_height_at_place w ≠ ⊤ ∧ m.global_height_at_place w ≠ ⊥) →
    m.adjusted_height = ((-((∑ᶠ w : HeightOneSpectrum (𝓞 L), (m.global_height_at_place w).toReal) +
      ∑ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log (m.embedding_weight_integral s).toReal) : ℝ) : EReal)

def zero_set_of_nonzero_poly_measure_zero : Prop :=
  ∀ (g : ℕ) (P : MvPolynomial (Fin g) ℂ), P ≠ 0 → volume {z : Fin g → ℂ | eval z P = 0} = 0

def archimedean_val_equality_from_ring_and_data : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : transcendence_basis_data_gaussian_theta_transformations L K g),
    m.ring ≤ m'.ring → (∀ j, (m.coord j : K) = m'.coord j) → (m.coeff : K) = m'.coeff →
    ∀ s : L →+* ℂ, m.embedding_weight_integral s = m'.embedding_weight_integral s

def equivalence_implies_archimedean_val_equality : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : transcendence_basis_data_gaussian_theta_transformations L K g),
    m.ring = m'.ring → m.same_exterior_form m' → ∀ s : L →+* ℂ, m.embedding_weight_integral s = m'.embedding_weight_integral s

def common_ring_existence : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : transcendence_basis_data_gaussian_theta_transformations L K g),
    ∃ n n' : transcendence_basis_data_gaussian_theta_transformations L K g, m.ring ≤ n.ring ∧ (∀ j, (m.coord j : K) = n.coord j) ∧
      (m.coeff : K) = n.coeff ∧ m'.ring ≤ n'.ring ∧ (∀ j, (m'.coord j : K) = n'.coord j) ∧
      (m'.coeff : K) = n'.coeff ∧ n.ring = n'.ring

def differentiability_of_periodic_function : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → ∀ (c : derivation_rank_kernel_structure g M) (z w : Fin g → ℂ),
    Differentiable ℂ fun t : ℂ => theta_series_with_shift_gaussian_theta_transformations_3 M τ (z + t • w) c

def ideal_is_prime_gaussian_theta_transformations_4 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    (extended_vanishing_ideal L i τ M).IsPrime

def homogeneous_component_in_ideal_gaussian_theta_transformations_2 : Prop :=
  ∀ (g M : ℕ), 0 < g → ∀ (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    ∀ P ∈ extended_vanishing_ideal L i τ M, ∀ d : ℕ, homogeneousComponent d P ∈ extended_vanishing_ideal L i τ M

def zero_monomial_not_in_ideal_gaussian_theta_transformations_4 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
    X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : derivation_rank_kernel_structure g M) ∉ extended_vanishing_ideal L i τ M

def existence_of_transcendence_basis_gaussian_theta_transformations : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∃ x : Fin g → intermediate_field_from_ratio hM ρ, IsTranscendenceBasis L x

def existence_of_module_with_property : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
      proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F),
        kernel_equals_evaluation_ideal L i τ M F ρ → ∃ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone

def prop_imp_differentiability_to_ideal_prime_gaussian_theta_transformations_2 : Prop := differentiability_of_periodic_function → ideal_is_prime_gaussian_theta_transformations_4

def prop_imp_zero_set_measure_to_archimedean_val : Prop := zero_set_of_nonzero_poly_measure_zero → archimedean_val_equality_from_ring_and_data

def prop_imp_zero_set_measure_to_equiv_val : Prop := zero_set_of_nonzero_poly_measure_zero → equivalence_implies_archimedean_val_equality

def prop_imp_smul_scaling_to_shift : Prop := smul_finite_val_scaling → smul_finite_val_shift

def prop_imp_homogeneous_and_prime_to_transcendence : Prop :=
  homogeneous_component_in_ideal_gaussian_theta_transformations_2 → ideal_is_prime_gaussian_theta_transformations_4 → existence_of_transcendence_basis_gaussian_theta_transformations

def prop_imp_transcendence_to_module_property : Prop := existence_of_transcendence_basis_gaussian_theta_transformations → existence_of_module_with_property

def transcendence_basis_valuation_subring_existence : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (g : ℕ) (x : Fin g → K'),
    IsTranscendenceBasis L' x → (⊤ : IntermediateField L' K').FG →
    ∀ (w' : HeightOneSpectrum (𝓞 L')) (t : L'), t ≠ 0 →
    w'.valuation L' t < 1 →
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L' K' (t ^ k) * a ∈ O) ∧
      ∃ b : K', b ≠ 0 ∧ ∀ (c : K') (ω : ⋀[K']^g Ω[K'⁄L']), kaehler_form_in_subring O c ω →
        ∃ a ∈ O, ω = (c * b * a) • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (x j)

def scalar_tower_height_one_nonempty : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → compatible_valuations w w' →
    (m.height_one_spectrum_valuation_set (K' := K') w w').Nonempty

def prop_imp_main_to_scalar_tower : Prop := transcendence_basis_valuation_subring_existence → scalar_tower_height_one_nonempty

end bounded_height_framework_2.gaussian_theta_transformations
