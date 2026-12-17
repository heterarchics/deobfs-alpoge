module
public import Proofs.intermediate_field_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open smooth_frame_approximation_height_bounds Dual valuation_independence_main_theorems NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

def subfield_is_closed_under_automorphisms_valuation_extension_main_theorems_2 : Prop := ∀ B : Subfield ℂ, Countable B → (∀ j : B →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : B, σ y = j y) ∧
  ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → σ z = z) → z ∈ B

def valuation_extends_to_complex : Prop := ∀ (E : Type) [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0),
  ∃ w : Valuation ℂ ℝ≥0, ∀ x, w (j x) = u x

def valuation_algebraic_independence_characterization : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (s : ultrametric_data) (J : Type) [Finite J], (∃ (w : _) (T : J → ℂ), valuation_formula_valuation_extension_main_theorems s w T) ∧
  ∀ (w : _) (T : J → ℂ), valuation_formula_valuation_extension_main_theorems s w T → AlgebraicIndependent dual_algebraic_closure_Q T ∧ (∀ c, w (algebraMap dual_algebraic_closure_Q ℂ c) = s.v c) ∧
    (∀ c, IsIntegral ℤ c → s.v c ≤ 1) ∧ ∀ y, algebraic_over_adjoined T y → ∃ c, w y = s.v c

def auxiliary_system_monotonicity : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (J : Type) (t : J → ℂ),
  (∀ (B : IntermediateField dual_algebraic_closure_Q ℂ) (c : J → ℂ), AlgebraicIndependent B t →
    ∃ D : Derivation dual_algebraic_closure_Q ℂ ℂ, (∀ y ∈ B, D y = 0) ∧ ∀ j, D (t j) = c j) ∧ ∀ (D : Derivation dual_algebraic_closure_Q ℂ ℂ) y,
  algebraic_over_adjoined t y → ((∀ j, D (t j) = 0) → D y = 0) ∧
    ∀ B : IntermediateField dual_algebraic_closure_Q ℂ, (∀ j, t j ∈ B ∧ D (t j) ∈ B) → y ∈ B → D y ∈ B

def valuation_filter_properties : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (I J : Type) [Fintype I] [Fintype J] (u : I → ℂ) (t : J → ℂ)
  (B : IntermediateField dual_algebraic_closure_Q ℂ), AlgebraicIndependent dual_algebraic_closure_Q (Sum.elim u t) →
  ((∀ y ∈ B, algebraic_over_adjoined u y) → ∀ (J' : Type) (x : J' → ℂ), AlgebraicIndependent dual_algebraic_closure_Q x →
    (∀ j, algebraic_over_adjoined t (x j)) → AlgebraicIndependent B x) ∧
  ((∀ z : Option I → B, ¬AlgebraicIndependent dual_algebraic_closure_Q z) → (∀ i, IsAlgebraic (adjoin B (Set.range t)) (u i)) →
    AlgebraicIndependent B t)

def valuation_approximation_property_valuation_extension_main_theorems {N : Type} [Field N] (w : Valuation N ℝ≥0) (E : Subfield N) (y : N) : Prop := (∃ c ∈ E, w y = w c) ∧
  (w y ≤ 1 → ∃ q : N[X], (∀ i, q.coeff i ∈ E ∧ w (q.coeff i) ≤ 1) ∧ w (q.eval y) < 1 ∧ w (q.derivative.eval y) = 1)

def galois_valuation_scheme (P : ∀ (E N : Type) [Field E] [Field N] [Algebra E N], Valuation N ℝ≥0 → N → Prop) : Prop :=
  ∀ (E N : Type) [Field E] [Field N] [Algebra E N] [FiniteDimensional E N] [IsGalois E N] w y, P E N w y

def irreducible_decomposition : Prop := galois_valuation_scheme fun E N _ _ _ w y => (∀ τ : N ≃ₐ[E] N, (∀ z, w (τ z) = w z) → τ y = y) →
  ∀ ε > 0, ∃ c, w (y - algebraMap E N c) < ε

def galois_valuation_integral_condition : Prop := galois_valuation_scheme fun E N _ _ _ w y =>
  (∀ τ : N ≃ₐ[E] N, (∀ z, w z ≤ 1 → w (τ z - z) < 1) → τ y = y) → valuation_approximation_property_valuation_extension_main_theorems w (algebraMap E N).fieldRange y

def valuation_subfield_extension_existence : Prop := ∀ (w : Valuation ℂ ℝ≥0) (E : Subfield ℂ) (Y : Finset ℂ), Countable E →
  (∀ y ∈ Y, IsAlgebraic E y) → ∃ (N M : Subfield ℂ) (I : Subgroup (ℂ ≃+* ℂ)), E ≤ N ∧ (∀ y ∈ Y, y ∈ N) ∧
    (∀ τ ∈ I, ∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) ∧ E ≤ M ∧ (∀ y, y ∈ M ↔ ∀ τ ∈ I, τ y = y) ∧
    ∀ y ∈ M, IsAlgebraic E y ∧ valuation_approximation_property_valuation_extension_main_theorems w E y

def number_field_valuation_scheme (P : ∀ [Algebra dual_algebraic_closure_Q ℂ] (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (J : Type), Valuation ℂ ℝ≥0 → (J → ℂ) →
    Subfield ℂ → Prop) : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (J : Type) [Finite J] s w (T : J → ℂ)
  (E M : Subfield ℂ), valuation_formula_valuation_extension_main_theorems s w T → E = Subfield.closure (Set.range (lift_to_extended_index K) ∪ Set.range T) → E ≤ M →
    (∀ y ∈ M, IsAlgebraic E y ∧ valuation_approximation_property_valuation_extension_main_theorems w E y) → P K J w T M

def derivation_valuation_bound_valuation_extension_main_theorems : Prop := number_field_valuation_scheme fun _ _ _ w T M => ∀ (D : Derivation dual_algebraic_closure_Q ℂ ℂ) (β : ℝ≥0),
  (∀ j, w (D (T j)) ≤ β) → ∀ y ∈ M, w y ≤ 1 → w (D y) ≤ β

def number_field_comap_valuation_scheme (P : ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (F : Type) [Field F] [Algebra K F], ℕ → Valuation F ℝ≥0 → Prop) :
    Prop := number_field_valuation_scheme fun K _ _ w _ M => ∀ (F : Type) [Field F] [Algebra K F] (g : ℕ) (x : Fin g → F)
  (ζ : F →+* ℂ), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K x → ζ.comp (algebraMap K F) = lift_to_extended_index K → (∀ y, ζ y ∈ M) → P K F g (w.comap ζ)

def valuation_comap_generator_property : Prop := number_field_comap_valuation_scheme fun K _ F _ _ g v => (∀ y, ∃ c, v y = v (algebraMap K F c)) ∧
  ∃ T : Fin g → F, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K T ∧ kahler_metric_condition (v.comap (algebraMap K F)) v T

def valuation_adjoin_integral_property : Prop := number_field_comap_valuation_scheme fun K _ F _ _ g v => ∃ T : Fin g → F, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K T ∧
  kahler_metric_condition (v.comap (algebraMap K F)) v T ∧ ∀ y, valuation_approximation_property_valuation_extension_main_theorems v (adjoin K (Set.range T)).toSubfield y

def valuation_integer_subalgebra_existence : Prop := number_field_comap_valuation_scheme fun K _ F _ _ _ v => ∃ O : Subalgebra (𝓞 K) F, is_adic_ring_condition K O ∧
  ∀ y ∈ O, v y ≤ 1

def dual_uniqueness_and_galois : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ) (φ : F) (x : Fin g → F)
  (χ : F →+* ℂ) (D : Fin g → Derivation dual_algebraic_closure_Q ℂ ℂ) (w : Valuation ℂ ℝ≥0) (β : ℝ≥0),
  ((∀ k c, D k (χ (algebraMap L F c)) = 0) → (∀ φ' x', eval_2 L φ x = eval_2 L φ' x' → pullback_section_to_ring φ x χ D = pullback_section_to_ring φ' x' χ D) ∧
    ∀ O : Set F, (∀ y ∈ O, w (χ y) ≤ 1 ∧ ∀ k, w (D k (χ y)) ≤ β) → differential_form_generated_by L O (eval_2 L φ x) →
      w (pullback_section_to_ring φ x χ D) ≤ β ^ g) ∧
  ∀ (G : ℕ) (E : Fin G → Derivation dual_algebraic_closure_Q ℂ ℂ) (c : Fin g → Fin G → ℂ), (∀ k i, w (c k i) ≤ β) →
    (∀ k j, D k (χ (x j)) = ∑ i, c k i * E i (χ (x j))) →
      w (pullback_section_to_ring φ x χ D) ≤ β ^ g * Finset.univ.sup fun I : Fin g → Fin G => w (pullback_section_to_ring φ x χ (E ∘ I))

def algebra_homomorphism_extension_property : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ], number_field_forall fun K E F _ _ _ _ _ _ a ψ => ∀ χ : E →+* ℂ,
  χ.comp (algebraMap K E) = (algebraMap dual_algebraic_closure_Q ℂ).comp a → ∃ b : F →ₐ[dual_algebraic_closure_Q] ℂ, (b : F →+* ℂ).comp ψ = χ ∧
    ∀ y, b y ∈ adjoin dual_algebraic_closure_Q (Set.range χ)

def equivariance_preserving : Prop := prop_forall_dimension fun K _ A m => A.dim ≠ 0 → ∃ (F : Type) (_ : Field F) (_ : Algebra dual_algebraic_closure_Q F)
  (ψ : A.function_field_adjoin →+* F), proper_flat_pullback_cover_structure (algebraMap K dual_algebraic_closure_Q) ψ ∧ lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) ∧
    ∀ [Algebra dual_algebraic_closure_Q ℂ], derivation_sum_condition A m.coeff fun j => m.coord j

def derivation_sum_sign_property : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (g : ℕ) φ
  (x : Fin g → A.function_field_adjoin) (R I : Type) [Fintype R] [Fintype I] (t : Option R → I → ℂ)
  (P : Option R → A.morphism_group (lift_to_extended_index K)) (χ : Option R → A.function_field_adjoin →+* ℂ), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K x → derivation_sum_condition A φ x →
  AlgebraicIndependent dual_algebraic_closure_Q (Function.uncurry t) → (∀ r, prime_avoids_spec_image (P r) (χ r) ∧ ∀ y, algebraic_over_adjoined (t r) (χ r y)) →
    ∃ ζ, prime_avoids_spec_image (∑ r, P r) ζ ∧ ∀ D : Fin g → Derivation dual_algebraic_closure_Q ℂ ℂ, (∀ k r i, D k (t (some r) i) = 0) →
      pullback_section_to_ring φ x ζ D = pullback_section_to_ring φ x (χ none) D ∨ pullback_section_to_ring φ x ζ D = -pullback_section_to_ring φ x (χ none) D

def discriminant_factorization_exists : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (L : intermediate_field_Q_abelian_variety_classification) [NumberField L],
  ∃ (J : Type) (_ : Fintype J) (θ θ' : J → dual_algebraic_closure_Q), integral_duality_condition L (discr L).natAbs θ θ'

def extended_discriminant_factorization : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (L : intermediate_field_Q_abelian_variety_classification) [NumberField L] (ι : Type) [Fintype ι] (G δ n : ℕ) u₀
  (l : ι → MvPolynomial (Fin G) dual_algebraic_closure_Q) (Φ : ι → _), n ≠ 0 → (∀ i, good_polynomial_structure_valuation_extension_main_theorems L δ n u₀ (l i) (Φ i)) →
    ∃ (L' : intermediate_field_Q_abelian_variety_classification) (_ : NumberField L') (J : Type) (_ : Fintype J) (θ θ' : J → dual_algebraic_closure_Q), L ≤ L' ∧
      (∀ i α, ((Φ i).map (ring_hom_from_pq u₀)).IsRoot α → α ∈ L') ∧
      integral_duality_condition L' ((discr L).natAbs * n ^ (Fintype.card ι * δ)) θ θ'

def hermitian_form_structure_matrix_quadratic_forms_2 : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (L : intermediate_field_Q_abelian_variety_classification) (m : ℕ) (J I R : Type) [Fintype J] [Fintype I] [Fintype R]
  (θ θ' : J → dual_algebraic_closure_Q) (T : I × J → ℂ) (τ : R → ℂ ≃+* ℂ), integral_duality_condition L m θ θ' → AlgebraicIndependent dual_algebraic_closure_Q T →
  (∀ r r', is_g_invariant_measurable ((τ r')⁻¹ * τ r) L → r = r') →
    AlgebraicIndependent dual_algebraic_closure_Q fun a : R × I => ∑ j, τ a.1 (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * T (a.2, j)

def valuation_fixed_point_under_galois : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (L L' : intermediate_field_Q_abelian_variety_classification) (G δ n : ℕ) u₀ l Φ (J : Type) [Fintype J] (θ : J → dual_algebraic_closure_Q) s w
  (T : Fin G × J → ℂ) (u : Fin G → ℂ) (y : ℂ), good_polynomial_structure_valuation_extension_main_theorems L δ n u₀ l Φ → n ≠ 0 → L ≤ L' →
  (∀ α, (Φ.map (ring_hom_from_pq u₀)).IsRoot α → α ∈ L') → (∀ j, IsIntegral ℤ (θ j)) → valuation_formula_valuation_extension_main_theorems s w T →
  (∀ i, u i = u₀ i + n ^ 2 * ∑ j, θ j • T (i, j)) → Φ.eval₂ (MvPolynomial.aeval u).toRingHom y = 0 →
    s.v n ≤ w (MvPolynomial.aeval u l) ∧ w y ≤ 1 ∧ ∀ (N : Subfield ℂ) (τ : ℂ ≃+* ℂ), y ∈ N → (∀ c, lift_to_extended_index L' c ∈ N) →
      is_g_invariant_measurable τ L' → (∀ i, τ (u i) = u i) → (∀ z ∈ N, w z ≤ 1 → w (τ z - z) < 1) → τ y = y

def universal_property_over_all_data (P : ∀ [Algebra dual_algebraic_closure_Q ℂ] (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (L : intermediate_field_Q_abelian_variety_classification) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ), abelian_variety_data A L W ι G δ n → Prop) : Prop :=
  ∀ [Algebra dual_algebraic_closure_Q ℂ] (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (L : intermediate_field_Q_abelian_variety_classification) [NumberField L] (W ι : Type)
    [AddCommGroup W] [Fintype ι] (G δ n : ℕ) (𝒞 : abelian_variety_data A L W ι G δ n), P K A L W ι G δ n 𝒞

def countable_subfield_closure_and_independence : Prop := universal_property_over_all_data fun _ _ _ L _ _ _ _ _ G _ _ 𝒞 => (∀ B : Subfield ℂ, Countable B →
  (∀ c, lift_to_extended_index L c ∈ B) → (∀ b χ, prime_avoids_spec_image (𝒞.down b) χ → number_field_p_adic_transfer 𝒞.p B b → ∀ y, χ y ∈ B) ∧
    (∀ a χ, prime_avoids_spec_image a χ → (∀ y, χ y ∈ B) → number_field_p_adic_transfer 𝒞.p B (𝒞.up a)) ∧
    ∀ b c, number_field_p_adic_transfer 𝒞.p B b → number_field_p_adic_transfer 𝒞.p B c → number_field_p_adic_transfer 𝒞.p B (b - c)) ∧
  ∀ u : Fin G → ℂ, AlgebraicIndependent dual_algebraic_closure_Q u →
    ∃ b χ, 𝒞.p b (𝒞.f none) ≠ 0 ∧ image_of_e_as_finset 𝒞.p 𝒞.f b = u ∧ prime_avoids_spec_image (𝒞.down b) χ

def ratio_field_dependence : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (W ι : Type) (p : W → ι → ℂ) (G : ℕ) (b : W), coordinate_dependence p G →
  ∀ z : Option (Fin G) → adjoin dual_algebraic_closure_Q (Set.range fun a : ι × ι => p b a.1 / p b a.2), ¬AlgebraicIndependent dual_algebraic_closure_Q z

def valuation_preserving_algebraic_independent_embedding : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ], dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (B : IntermediateField dual_algebraic_closure_Q ℂ) (w : Valuation ℂ ℝ≥0), dual_structure_full s v T → Countable B →
  (∀ c, w (algebraMap dual_algebraic_closure_Q ℂ c) = s.v c) → (∀ y ∈ B, ∃ c, w y = s.v c) → ∃ (a : F →ₐ[dual_algebraic_closure_Q] ℂ) (w' : Valuation ℂ ℝ≥0),
    AlgebraicIndependent B (a ∘ T) ∧ (∀ y, w' (a y) = v y) ∧ ∀ y ∈ B, w' y = w y

def derivation_bound_on_ratios : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (W ι : Type) [Add W] [Fintype ι] (p : W → ι → ℂ) (n : ℕ) (b c : W) (i₀ : ι)
  (w : Valuation ℂ ℝ≥0) (D : Derivation dual_algebraic_closure_Q ℂ ℂ), multiplication_closure_property p n → n ≠ 0 → p b ≠ 0 → p c ≠ 0 →
  (∀ i j, w (p b i / p b j) ≤ 1 → w (D (p b i / p b j)) ≤ 1) → (∀ i j, D (p c i / p c j) = 0) →
  (∀ i, w n * w (p (b + c) i) ≤ w (p (b + c) i₀)) → ∀ i, w n ^ 4 * w (D (p (b + c) i / p (b + c) i₀)) ≤ 1

def reduction_to_base_case (P : ∀ [Algebra dual_algebraic_closure_Q ℂ] (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (L : intermediate_field_Q_abelian_variety_classification) [NumberField L]
    (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n g : ℕ), abelian_variety_data A L W ι G δ n → A.function_field_adjoin →
      (Fin g → A.function_field_adjoin) → ultrametric_data → ℝ≥0∞ → Prop) : Prop := universal_property_over_all_data fun K _ A L _ W ι _ _ G δ n 𝒞 =>
  ∀ (g : ℕ) φ (x : Fin g → A.function_field_adjoin) (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] (ψ : A.function_field_adjoin →+* F) s,
    proper_flat_pullback_cover_structure (algebraMap K dual_algebraic_closure_Q) ψ → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K x → derivation_sum_condition A φ x →
      P K A L W ι G δ n g 𝒞 φ x s (dual_supremum_level s (ψ φ) (ψ ∘ x))

def trivial_square_zero_spec : Prop := reduction_to_base_case fun _ _ _ _ _ _ _ _ _ G _ n g 𝒞 φ x s t => ∀ (w : Valuation ℂ ℝ≥0) b χ
  (E : Fin G → Derivation dual_algebraic_closure_Q ℂ ℂ), 𝒞.p b (𝒞.f none) ≠ 0 → AlgebraicIndependent dual_algebraic_closure_Q (image_of_e_as_finset 𝒞.p 𝒞.f b) →
  prime_avoids_spec_image (𝒞.down b) χ → (∀ c, w (algebraMap dual_algebraic_closure_Q ℂ c) = s.v c) →
  (∀ y, algebraic_over_adjoined (image_of_e_as_finset 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c) → (∀ i, s.v n * w (boltzmann_factor 𝒞.p 𝒞.f b i) ≤ 1) →
  (∀ i j, E i (image_of_e_as_finset 𝒞.p 𝒞.f b j) = if i = j then 1 else 0) →
    s.v n ^ (4 * g) * t ≤ (Finset.univ.sup fun I : Fin g → Fin G => w (pullback_section_to_ring φ x χ (E ∘ I)) : ℝ≥0)

def dual_extension_main_theorem : Prop := reduction_to_base_case fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t =>
  ∀ c ∈ integral_form_conductor_set K (𝓞 K) (eval_2 K φ x),
    s.v (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

def zero_dimensional_algebra_ring_homomorphism : Prop := prop_forall_dimension fun K _ A m => A.dim = 0 → ∃ ψ : A.function_field_adjoin →+* dual_algebraic_closure_Q,
  proper_flat_pullback_cover_structure (algebraMap K dual_algebraic_closure_Q) ψ ∧ lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) ∧ weak_weight_structure (algebraMap K dual_algebraic_closure_Q)
    (integral_form_conductor_set K (𝓞 K) (m.canonical_kahler_generator K A.function_field_adjoin)) (ψ m.coeff) fun j => ψ (m.coord j)

def height_bound_via_coefficients : Prop := number_field_forall fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g) (n : ℕ) (H H' : ℝ),
  n ≠ 0 → lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) → (∀ c ∈ integral_form_conductor_set L (𝓞 L) (m.canonical_kahler_generator L K),
    ∀ s : ultrametric_data, s.v (n * a c) * dual_supremum_level s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1) → height_bound_property_smooth_frame_approximation_height_bounds m H →
      H + Real.log n ≤ H' → height_bound_condition_smooth_frame_approximation_height_bounds m (integral_form_conductor_set L (𝓞 L) (m.canonical_kahler_generator L K)) H'

def polynomial_growth_condition_valuation_extension_main_theorems : Prop := ∀ c, covering_space_lift_exists c → height_bound_with_error_valuation_extension_main_theorems fun g d => g * ((c g d + 7) * c g d)

structure verification_structure_A : Prop extends dual_structure_bundle where
  separable_independence_preservation_property : adjoin_linear_independence_valuation
  independence_axiom_property : pi_measure_box
  valuation_existence_instance : valuation_existence_valuation_independence_main_theorems
  embedding_structure_valuation_independence_properties : embedding_structure_sieve_bilinear_intersection_axioms
  between : is_convex_comb_tag
  congruence_implies_bound : prop_congruence_to_bound
  galois_point_extension : quotient_map_properties
  nonzero_coefficient_instance : integrality_criterion_valuation
  ideal_height_to_bound_instance : prop_ideal_height_to_bound
  valuation_ring_smooth_frame_criterion_smooth_frame_approximation_height_bounds_3 : smooth_formally_etale_criteria
  polarization_data_result : polarization_data_polarization_and_intertwining_lift
  ackermann_dual_height_bound : ∃ R C, dual_height_bound_statement_dual_space_heights R C

structure birational_geometry_bundle_valuation_extension_main_theorems : Prop where
  automorphism_count_bound_property_instance : subfield_is_closed_under_automorphisms_valuation_extension_main_theorems_2
  valuation_extends_to_complex_2 : verification_structure_A → valuation_extends_to_complex
  birational_implies_valuation : verification_structure_A → valuation_extends_to_complex → valuation_algebraic_independence_characterization
  aux_monotonicity : auxiliary_system_monotonicity
  exchange : valuation_filter_properties
  decomposition : irreducible_decomposition
  inertia : irreducible_decomposition → galois_valuation_integral_condition
  galois_stabilizer_subgroup : subfield_is_closed_under_automorphisms_valuation_extension_main_theorems_2 → galois_valuation_integral_condition → valuation_subfield_extension_existence
  birational_implication : verification_structure_A → valuation_algebraic_independence_characterization → derivation_valuation_bound_valuation_extension_main_theorems
  implies_comap_generator : verification_structure_A → valuation_algebraic_independence_characterization → valuation_comap_generator_property
  birational_implication_2 : verification_structure_A → valuation_algebraic_independence_characterization → valuation_comap_generator_property → valuation_adjoin_integral_property
  h_jacobian_criterion : verification_structure_A → valuation_algebraic_independence_characterization → valuation_comap_generator_property → valuation_adjoin_integral_property → valuation_integer_subalgebra_existence
  dual_uniqueness_and_galois_instance : dual_uniqueness_and_galois
  option_elim_rational : verification_structure_A → algebra_homomorphism_extension_property
  invariant : verification_structure_A → auxiliary_system_monotonicity → dual_uniqueness_and_galois → algebra_homomorphism_extension_property → equivariance_preserving
  derivation_sign_prop : verification_structure_A → auxiliary_system_monotonicity → valuation_filter_properties → derivation_sum_sign_property
  disc_factor_exists : discriminant_factorization_exists
  disc_factorization_impl : discriminant_factorization_exists → extended_discriminant_factorization
  hermitian_form_matrix : hermitian_form_structure_matrix_quadratic_forms_2
  galois_fixed_point : valuation_algebraic_independence_characterization → valuation_fixed_point_under_galois
  main_implication_27 : verification_structure_A → subfield_is_closed_under_automorphisms_valuation_extension_main_theorems_2 → countable_subfield_closure_and_independence
  ratio_field_dependence_2 : ratio_field_dependence
  numerator_witt_in_away : verification_structure_A → valuation_extends_to_complex → valuation_preserving_algebraic_independent_embedding
  derivation_bound_2 : derivation_bound_on_ratios
  tangent : verification_structure_A → auxiliary_system_monotonicity → valuation_filter_properties → dual_uniqueness_and_galois → countable_subfield_closure_and_independence → ratio_field_dependence → valuation_preserving_algebraic_independent_embedding → derivation_bound_on_ratios →
    trivial_square_zero_spec
  reduce_to_single_pivot : verification_structure_A → valuation_algebraic_independence_characterization → auxiliary_system_monotonicity → valuation_subfield_extension_existence → derivation_valuation_bound_valuation_extension_main_theorems → valuation_integer_subalgebra_existence → dual_uniqueness_and_galois → derivation_sum_sign_property →
    extended_discriminant_factorization → hermitian_form_structure_matrix_quadratic_forms_2 → valuation_fixed_point_under_galois → countable_subfield_closure_and_independence → trivial_square_zero_spec → dual_extension_main_theorem
  auxiliary_nat_function_t_def : verification_structure_A → valuation_algebraic_independence_characterization → valuation_integer_subalgebra_existence → zero_dimensional_algebra_ring_homomorphism
  constant_log_degree_bound : verification_structure_A → height_bound_via_coefficients
  birational_chain : verification_structure_A → equivariance_preserving → dual_extension_main_theorem → zero_dimensional_algebra_ring_homomorphism → height_bound_via_coefficients → polynomial_growth_condition_valuation_extension_main_theorems

theorem birational_geometry_bundle_valuation_extension_main_theorems.of_target (S : birational_geometry_bundle_valuation_extension_main_theorems) (k : verification_structure_A) : polynomial_growth_condition_valuation_extension_main_theorems :=
  have extend : valuation_extends_to_complex := S.valuation_extends_to_complex_2 k
  have gauss_norm : valuation_algebraic_independence_characterization := S.birational_implies_valuation k extend
  have basis : valuation_comap_generator_property := S.implies_comap_generator k gauss_norm
  have smooth : valuation_integer_subalgebra_existence := S.h_jacobian_criterion k gauss_norm basis (S.birational_implication_2 k gauss_norm basis)
  have fields : countable_subfield_closure_and_independence := S.main_implication_27 k S.automorphism_count_bound_property_instance
  S.birational_chain k (S.invariant k S.aux_monotonicity S.dual_uniqueness_and_galois_instance (S.option_elim_rational k))
    (S.reduce_to_single_pivot k gauss_norm S.aux_monotonicity (S.galois_stabilizer_subgroup S.automorphism_count_bound_property_instance (S.inertia S.decomposition))
      (S.birational_implication k gauss_norm) smooth S.dual_uniqueness_and_galois_instance (S.derivation_sign_prop k S.aux_monotonicity S.exchange)
      (S.disc_factorization_impl S.disc_factor_exists) S.hermitian_form_matrix (S.galois_fixed_point gauss_norm) fields
      (S.tangent k S.aux_monotonicity S.exchange S.dual_uniqueness_and_galois_instance fields S.ratio_field_dependence_2 (S.numerator_witt_in_away k extend) S.derivation_bound_2))
    (S.auxiliary_nat_function_t_def k gauss_norm smooth) (S.constant_log_degree_bound k)

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
