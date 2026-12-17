module
public import Proofs.proper_integral_group_scheme
public import Proofs.different_ramification_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open NumberField IsDedekindDomain Module MvPolynomial

def abelian_surface_height_bound_gaussian_theta_transformations_2 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∀ d : ℕ, ∃ C : ℝ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K),
      finrank ℚ K = d → A.dim = g → A.is_abelian_variety →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.galois_triviality_on_torsion w) →
      ∀ m : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin g, m.integrality_condition_valuation_transcendence →
        m.adjusted_height ≤ (((g + ε) *
          (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C : ℝ) : EReal)

def main_existence_statement_gaussian_theta_transformations_2 : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, ∃ D : ℕ, 0 < D ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → symmetric_positive_definite_imag Ω → A.has_periodicity_condition σ Ω →
      (∀ w ∉ S, A.galois_triviality_on_torsion w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : shift_pair A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D ∧ i.comp (algebraMap K L) = σ ∧
        proportional_to_embedding i (theta_series_zero_linear_term M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.galois_triviality_extends_to_L (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
          Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def main_conclusion_statement_gaussian_theta_transformations : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ), symmetric_positive_definite_imag Ω → A.has_periodicity_condition σ Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : shift_pair A.dim M → L), i.comp (algebraMap K L) = σ →
      proportional_to_embedding i (theta_series_zero_linear_term M Ω) y → A.galois_triviality_extends_to_L (4 * M ^ 2) j →
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (ρ : MvPolynomial (shift_pair A.dim M) L →ₐ[L] F)
      (φ : A.function_field_adjoin →+* intermediate_field_from_ratio hM ρ), kernel_equals_evaluation_ideal L i Ω M F ρ ∧
      commuting_square_compatible (algebraMap K L) (algebraMap K A.function_field_adjoin)
        (algebraMap L (intermediate_field_from_ratio hM ρ)) φ

def morphism_lifting_property : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    ∀ m : transcendence_basis_data_gaussian_theta_transformations K E g, ∃ m' : transcendence_basis_data_gaussian_theta_transformations L E' g,
      (∀ j, (m'.coord j : E') = φ (m.coord j)) ∧ (m'.coeff : E') = φ m.coeff ∧
      ∀ s : L →+* ℂ, m'.embedding_weight_integral s = m.embedding_weight_integral (s.comp (algebraMap K L))

def embedding_sum_scaling_gaussian_theta_transformations : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : (K →+* ℂ) → ℝ),
    ∑ s : L →+* ℂ, f (s.comp (algebraMap K L)) = (finrank K L : ℝ) * ∑ s : K →+* ℂ, f s

def height_bound_under_morphism_gaussian_theta_transformations : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : transcendence_basis_data_gaussian_theta_transformations K E g) (m' : transcendence_basis_data_gaussian_theta_transformations L E' g), m.integrality_condition_valuation_transcendence → m'.integrality_condition_valuation_transcendence →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      m'.total_height_sum ≤ ((finrank K L : ℝ) : EReal) * m.total_height_sum

def local_factor_scaling : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ (m : transcendence_basis_data_gaussian_theta_transformations K E g) (m' : transcendence_basis_data_gaussian_theta_transformations L E' g), m.integrality_condition_valuation_transcendence → m'.integrality_condition_valuation_transcendence →
      (∀ j, (m'.coord j : E') = φ (m.coord j)) → (m'.coeff : E') = φ m.coeff →
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)),
        w'.asIdeal.under (𝓞 K) = w.asIdeal →
        m'.global_height_at_place w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) :
          EReal) * m.global_height_at_place w

def sum_local_factor_scaling : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (f : HeightOneSpectrum (𝓞 K) → EReal) (f' : HeightOneSpectrum (𝓞 L) → EReal),
    (∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)), w'.asIdeal.under (𝓞 K) = w.asIdeal →
      f' w' = (((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) : EReal) * f w) →
    ((∑' w', (f' w').toENNReal : ENNReal) : EReal) - ((∑' w', (-f' w').toENNReal : ENNReal) : EReal) =
      ((finrank K L : ℝ) : EReal) *
        (((∑' w, (f w).toENNReal : ENNReal) : EReal) - ((∑' w, (-f w).toENNReal : ENNReal) : EReal))

def implication_chain_height : Prop :=
  local_factor_scaling → sum_local_factor_scaling → height_bound_under_morphism_gaussian_theta_transformations

def integrality_range_property : Prop :=
  ∀ (F : Type) [Field F] (A : geometrically_integral_proper_over_spec F) (x : A.function_field_adjoin), IsIntegral F x →
    x ∈ Set.range (algebraMap F A.function_field_adjoin)

def height_lower_bound_lifting : Prop :=
  ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E'),
    commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ →
    (∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E)) →
    ∀ m : transcendence_basis_data_gaussian_theta_transformations K E g, m.integrality_condition_valuation_transcendence → ∃ m' : transcendence_basis_data_gaussian_theta_transformations L E' g, m'.integrality_condition_valuation_transcendence ∧
      ((finrank K L : ℝ) : EReal) * m.adjusted_height ≤ m'.adjusted_height

def implication_chain_height_lower : Prop :=
  morphism_lifting_property → embedding_sum_scaling_gaussian_theta_transformations → height_bound_under_morphism_gaussian_theta_transformations → height_lower_bound_lifting

def discriminant_bound_gaussian_theta_transformations_2 : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C

def implication_chain_discriminant : Prop := discriminant_bound_with_ramified_primes → discriminant_bound_gaussian_theta_transformations_2

end bounded_height_framework.gaussian_theta_transformations
