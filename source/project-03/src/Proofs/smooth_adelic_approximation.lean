module
public import Proofs.kaehler_differential_forms
public import Proofs.height_bound_admissible
public import Proofs.galois_degree_discriminant_bound
public import Proofs.kahler_differential_nonvanishing

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Height Module height_discriminant_degree_bounds
open scoped Nat

def neron_model_factorization : Prop := universal_property_over_localizations fun L R _ _ _ A 𝒩 => 𝒩.unique_extension_property_neron_model_extension_sets → ∀ O : Subalgebra (𝓞 L) A.functionField_abelian_scheme_morphisms,
  is_adic_ring_condition L O → (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.germ_image_set z ⊆ O

def proper_approximation_property_smooth_frame_approximation_height_bounds_3 : Prop := universal_property_over_localizations fun L R _ _ _ A 𝒩 => IsProper 𝒩.hom →
  ∀ O : ValuationSubring A.functionField_abelian_scheme_morphisms, (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.germ_image_set z ⊆ O

def smooth_local_algebra (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K) : Prop :=
  IsLocalRing O ∧ IsFractionRing O K ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def smooth_approximation_stalk_maps : Prop := universal_property_over_localizations fun L R _ _ _ A 𝒩 => ∀ z, ∃ O : Subalgebra (𝓞 L) A.functionField_abelian_scheme_morphisms,
  smooth_local_algebra L O ∧ 𝒩.germ_image_set z = O ∧ ∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O

def integrally_closed_subalgebra_conjectures : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K) (ω : ⋀[K]^g Ω[K⁄L]), finrank K Ω[K⁄L] = g → smooth_local_algebra L B →
    (∀ O, is_adic_ring_condition L O → B ≤ O → differential_form_generated_by L O ω) → differential_form_generated_by L B ω

def full_equivalence_data : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L],
  ∃ (A : geometrically_integral_proper_over_spec L) (𝒩 : smooth_model_structure A R), 𝒩.unique_extension_property_neron_model_extension_sets ∧ IsProper 𝒩.hom

def functoriality_adelic_ring : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] (a : L →+* L')
  (A : geometrically_integral_proper_over_spec L), ∃ (A' : geometrically_integral_proper_over_spec L') (ψ : A.functionField_abelian_scheme_morphisms →+* A'.functionField_abelian_scheme_morphisms),
    commuting_square_compatible a (algebraMap L _) (algebraMap L' _) ψ

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

structure triple_valuation_structure (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (T : Fin g → K) : Prop where
  smooth : is_adic_ring_condition L O
  above : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1
  mem : ∀ i, T i ∈ O
  indep : AlgebraicIndependent L T
  span : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)

def descends_to_all_extensions (K : Type) [Field K] [Algebra L K] (w : HeightOneSpectrum (𝓞 L)) (P : ∀ (L' K' : Type) [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], HeightOneSpectrum (𝓞 L') → Prop) : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] w',
    commuting_square_compatible (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') → compatible_valuations w w' →
      P L' K' w'

def formally_smooth_valuation_extension : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ) w
  (O : Subalgebra (𝓞 L) K) (T : Fin g → K), triple_valuation_structure w O T → descends_to_all_extensions K w fun _ K' _ _ _ _ _ w' =>
    ∃ O', triple_valuation_structure w' O' (algebraMap K K' ∘ T) ∧ ∀ x ∈ O, algebraMap K K' x ∈ O'

def smooth_formally_etale_criteria : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K) (T : Fin g → K), AlgebraicIndependent L T →
  FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K → height_one_spectrum_integral_condition w T O →
  (∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) →
  (∀ x ∈ O, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
    O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1) →
  ∃ O' : Subalgebra (𝓞 L) K, (O' : Set K) = O ∧ triple_valuation_structure w O' T

def trace_bilinear_discriminant (Q : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (g δ l : ℕ) (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K), l.Prime → (l : 𝓞 L) ∈ w.asIdeal → Q δ l →
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → AlgebraicIndependent L u →
  FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
  finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    ¬descends_to_all_extensions K w fun L' K' _ _ _ _ _ w' => ¬∃ (u₀ : Fin g → L') (O : Subalgebra (𝓞 L') K'),
      (∀ i, w'.valuation L' (u₀ i) ≤ 1) ∧
        triple_valuation_structure w' O fun i => (algebraMap K K' (u i) - algebraMap L' K' (u₀ i)) / c δ l

def derivation_based_smooth_frame : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g l E : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (R : Subring K) (u : Fin g → R) (D : Fin g → Derivation L K K) (ev : R →+* L),
  l.Prime → (l : 𝓞 L) ∈ w.asIdeal → AlgebraicIndependent L (fun i => (u i : K)) → IsFractionRing R K →
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K →
  (∀ c : L, w.valuation L c ≤ 1 → ∃ h : algebraMap L K c ∈ R, ev ⟨_, h⟩ = c) → (∀ r, w.valuation L (ev r) ≤ 1) →
  (∀ i j, D j (u i) = if i = j then (l : K) ^ E else 0) → (∀ j, ∀ r ∈ R, D j r ∈ R) →
    ∃ O : Subalgebra (𝓞 L) K, triple_valuation_structure w O fun i => (u i - algebraMap L K (ev (u i))) / l ^ (E + 2)

def trivial_approximation_bound_condition : Prop := trace_bilinear_discriminant (· < ·) fun _ _ => 1
def factorial_power_approximation_bound_condition : Prop := trace_bilinear_discriminant (fun _ _ => True) fun δ l => l ^ (2 * padicValNat l δ ! + 4)

def valuation_quadratic_bound_smooth_frame_approximation_height_bounds {ι : Type} (m : transcendence_basis_data_gaussian_theta_transformations L K g) (y : ι → L) (a : L) : Prop :=
  base_change_transfer L K fun L' K' _ _ _ _ _ => ∀ c ∈ integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K'), ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w' : HeightOneSpectrum (𝓞 L'),
      ∃ b, w'.valuation L' (c * j a) ≤ w'.valuation L' (j (y b)) ^ 2

def height_one_spectrum_transfer : Prop := ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : derivation_rank_kernel_structure g M → L)
  (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
  (m m₀ : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (a : L) (N₁ δ : ℕ),
  ρ (.X (zero_cocycle hM)) ≠ 0 → y ≠ 0 → 0 < N₁ → exterior_power_integral_condition hM ρ y m₀ N₁ →
  algebraic_independence_finite_rank hM ρ δ → m.eval_2 = algebraMap L (intermediate_field_from_ratio hM ρ) a • m₀.eval_2 →
  (∀ x : intermediate_field_from_ratio hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    valuation_quadratic_bound_smooth_frame_approximation_height_bounds m y (a * (N₁ * δ ! ^ (6 * g) : ℕ))

def nonzero_conductor_element (m : transcendence_basis_data_gaussian_theta_transformations L K g) : Prop :=
  base_change_transfer L K fun L' K' _ _ _ _ _ => ∃ c ∈ integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K'), c ≠ 0

def height_bound_property_smooth_frame_approximation_height_bounds (m : transcendence_basis_data_gaussian_theta_transformations L K g) (H : ℝ) : Prop :=
  base_change_transfer L K fun L' K' _ _ _ _ _ => height_bound_condition_smooth_frame_approximation_height_bounds m (integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K')) H

def integrality_norm_valuation_bounds : Prop := ∀ (g : ℕ) (L K ι : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
  (m : transcendence_basis_data_gaussian_theta_transformations L K g) (y : ι → L) (a : L) (N : ℕ) (b : ℝ), y ≠ 0 → a ≠ 0 → 0 < N → 0 < b → m.place_good_condition →
  nonzero_conductor_element m → valuation_quadratic_bound_smooth_frame_approximation_height_bounds m y (a * N) → (∀ s : L →+* ℂ, Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b ≤
    Real.log (m.embedding_weight_integral s).toReal / 2) → height_bound_property_smooth_frame_approximation_height_bounds m (2 * logHeight y / finrank ℚ L + Real.log N - Real.log b)

def height_bound_base_change : Prop := ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field E] [Algebra K E] [Field E'] [Algebra L E'] (ψ : E →+* E') (m : transcendence_basis_data_gaussian_theta_transformations K E g) (m' : transcendence_basis_data_gaussian_theta_transformations L E' g),
  commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') ψ → (∀ j, (m'.coord j : E') = ψ (m.coord j)) →
  (m'.coeff : E') = ψ m.coeff → (∀ s : L →+* ℂ, m'.embedding_weight_integral s = m.embedding_weight_integral (s.comp (algebraMap K L))) →
    (nonzero_conductor_element m' ↔ nonzero_conductor_element m) ∧ ∀ H, height_bound_property_smooth_frame_approximation_height_bounds m' H → height_bound_property_smooth_frame_approximation_height_bounds m H

def conductor_nonzero_for_all_m : Prop := bounded_dim_predicate (fun _ _ _ => 0) fun _ _ _ _ m _ => nonzero_conductor_element m

def height_bound_with_correction (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℝ) : Prop := ∀ g : ℕ, 0 < M₀ g ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g ∣ M →
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (y : derivation_rank_kernel_structure g M → L), proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    ideal_base_change_property L i τ M → ∀ (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F), kernel_equals_evaluation_ideal L i τ M F ρ →
      ∀ m : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g, m.place_good_condition → nonzero_conductor_element m →
        height_bound_property_smooth_frame_approximation_height_bounds m (2 * logHeight y / finrank ℚ L + C g M)

def height_to_conductor_bound : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : transcendence_basis_data_gaussian_theta_transformations L K g) (H : ℝ), (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → m.place_good_condition →
    height_bound_property_smooth_frame_approximation_height_bounds m H → m.adjusted_height ≤ ((finrank ℚ L * H : ℝ) : EReal)

def degree_bound_formula_smooth_frame_approximation_height_bounds (M₁ : ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let M := 8 * M₁ g n * M₂ g
  let D := explicit_degree_bound_height_discriminant_degree_bounds M g d
  (g + 1) * (D * d * (D + D !)) + ∑ d' ∈ Finset.range (D * d + 1), C₁ g n M d' + C₂ g M

def theorem_chain_one_smooth_frame_approximation_height_bounds : Prop := neron_model_factorization → proper_approximation_property_smooth_frame_approximation_height_bounds_3 → smooth_approximation_stalk_maps → integrally_closed_subalgebra_conjectures → model_conductor_agreement
def valuation_subring_main_results : Prop := valuation_subring_extension_property_gaussian_theta_transformations → smooth_formally_etale_criteria → trivial_approximation_bound_condition
def valuation_power_series_derivations : Prop := smooth_formally_etale_criteria → derivation_based_smooth_frame
def valuation_specialization_derivations : Prop := derivation_integrality_bound → derivation_based_smooth_frame → factorial_power_approximation_bound_condition
def eight_hypotheses_imply_smooth_frame_extension : Prop := valuation_subring_extension_property_gaussian_theta_transformations → transcendence_basis_extension_property_gaussian_theta_transformations → scalar_compat_under_base_change → smooth_formally_etale_criteria → formally_smooth_valuation_extension →
  trivial_approximation_bound_condition → factorial_power_approximation_bound_condition → height_one_spectrum_transfer
def kahler_differential_covering : Prop := bounded_ratios_in_valuation_subring → differential_form_expansion_in_adjoined_basis → main_existence_statement_gaussian_theta_transformations_2 → main_conclusion_statement_gaussian_theta_transformations →
  morphism_lifting_property → height_bound_base_change → conductor_nonzero_for_all_m
def asymptotic_log_counting_bound_with_factorial_correction : Prop := height_one_spectrum_transfer → integrality_norm_valuation_bounds → height_bound_base_change →
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), level_function_with_bounds L N δ b → (∀ g, 0 < R g) →
    (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM) → height_bound_with_correction (fun g => L g * R g)
      fun g M => Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))
def height_inequality_bounds : Prop := height_bound_base_change → conductor_nonzero_for_all_m → degree_bound_with_explicit_formula → main_conclusion_statement_gaussian_theta_transformations →
  morphism_lifting_property → discriminant_bound_with_explicit_error_height_discriminant_degree_bounds → algebraic_independence_transfer_gaussian_theta_transformations_2 →
  ∀ M₁ M₂ C₁ (C₂ : ℕ → ℕ → ℕ), single_map_equivalence_data.height_bound_property_admissible_structure_main_existence_3 M₁ C₁ → (height_bound_with_correction M₂ fun g M => C₂ g M) →
    height_bound_via_transfer_smooth_frame_approximation_height_bounds (degree_bound_formula_smooth_frame_approximation_height_bounds M₁ M₂ C₁ C₂)
def height_bound_implies_integral_extension_property : Prop := model_conductor_agreement → ∀ C, height_bound_via_transfer_smooth_frame_approximation_height_bounds C → existence_of_integral_extension_with_property C
def valuation_height_one_bounds : Prop := formally_smooth_valuation_extension → height_compatibility_under_extension_gaussian_theta_transformations_2 → local_height_lower_bound_via_extension → height_to_conductor_bound

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
