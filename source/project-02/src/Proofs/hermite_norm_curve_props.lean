import Proofs.nodal_family_adele_norms
import Proofs.spec_valuation_integral_scheme

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory smooth_proper_integral_curve
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure large_curve_properties_bundle : Prop where
  feasible_set_def : hypothesis_bundle_cocycle_weight_difference
  centre : smooth_proper_integral_curve.special_inverse_set
  sections : smooth_proper_integral_curve.divisor_class_properties
  dedekind_valuation_local_props : curve_valuation_bijection
  lindelof_match : lindelof_matches_concrete_definition
  lindelof_scaling : lindelof_scaling_identity
  powers : power_lift_condition
  subring_membership_2 : valuation_subring_membership_via_derivation
  separating_polynomial_def : conjecture_main_properties
  standard : transcendental_valuation_structure
  dedekind_val_props_2 : dedekind_valuation_properties
  pushout_preserves : pushout_preserves_transcendence_and_degree
  rank : derivation_interpolation_data.frobenius_energy_measure
  cramer : derivation_interpolation_data.cramer_rule_determinant
  delta_image_ideal_2 : derivation_interpolation_data.delta_image_ideal_properties
  nonempty_extension_existence_valuation_ideal_multiplicative_properties : valuation_transfer_main
  tensor_product_is_integral_domain_scheme_height_bounds : geometric_structure_bundle
  branch : smooth_proper_integral_curve.tower_solution
  analytic_solution_set : root_continuation_monodromy
  transcendental_adjoin_pres : transcendental_adjoin_preservation
  measurability_integral_bound_2 : derivation_interpolation_data.measurability_integral_bound
  embed : derivation_interpolation_data.witt_vector_coeff_bounds
  local_smoothness : derivation_interpolation_data.local_smoothness_from_nonzero_derivation
  jacobian_presentation : jacobian_presentation_property
  function_field_stalk_valuation : derivation_interpolation_data.valuation_ring_axioms_integral_scheme
  main_result_279 : derivation_interpolation_data.evaluation_at_maximal_ideal
  quasi_theta_properties : derivation_interpolation_data.affine_open_valuation_axioms
  restrict : derivation_interpolation_data.iterative_approximation_estimates
  eval_mv_poly_at_z : derivation_interpolation_data.curve_over_field_axiom
  affine_open_finite_gen_2 : derivation_interpolation_data.affine_open_subalgebra_finite_gen

section
variable {E K : Type} [Field E] [Field K] [Algebra E K]

def character_integral_power_mean (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → K) (t : K) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : padic_norm_bounds K σ // χ.1 t = T}, ‖∑ j, c j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ)

variable [NumberField E]

def bounded_degree_set (v : FinitePlace E) : ValuationSubring E := (v.maximalIdeal.valuation E).valuationSubring

end

def hermite_minimum_norm (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, N (γ k) ^ (m / 2 : ℝ)

def index {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (M : Submodule R V) {n : ℕ} (s : Fin n → V) : ℕ :=
  (Submodule.span R (.range s)).toAddSubgroup.relIndex M.toAddSubgroup

structure norm_structure_extended_scheme_height_properties (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : Prop where
  finite : ∀ c, N c < ⊤
  continuous : Continuous N
  pos : ∀ c ≠ 0, 0 < N c
  smul : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c

def single_field_property_wrapper (P : ∀ {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K], Derivation E K K → K → ℕ → Prop) :
    Prop := holds_for_all_number_field_extensions_field_extension_valuation fun E K _ _ _ _ => ∀ (d : Derivation E K K) (t : K) (m : ℕ), Transcendental E t → d t = 1 →
  (∀ u, D E K u = d u • D E K t) → 0 < m → P d t m

def two_field_property_wrapper (P : ∀ {E K L K' : Type} [Field E] [NumberField E] [Field K] [Field L] [NumberField L] [Field K']
    [Algebra E K] [Algebra E L] [Algebra K K'] [Algebra L K'], Derivation E K K → Derivation L K' K' → K → ℕ → Prop) :
    Prop := single_field_property_wrapper fun {E K} _ _ _ _ d t m => ∀ (L K' : Type) [Field L] [NumberField L] [Field K'] [Algebra E L]
  [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K'] (d' : Derivation L K' K'),
  IntermediateField.adjoin L (Set.range (algebraMap K K')) = ⊤ → (∀ a, d' (algebraMap K K' a) = algebraMap K K' (d a)) →
  (∀ u, D L K' u = d' u • D L K' (algebraMap K K' t)) → P d d' t m

def scheme_property_wrapper (P : ∀ {E A : Type} [Field E] [NumberField E] [CommRing A] [Algebra A E] (C : smooth_proper_integral_curve E)
    [Algebra A C.field] {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of A)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (E A : Type) [Field E]
  [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : smooth_proper_integral_curve E)
  [Algebra A C.field] [IsScalarTower A E C.field] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳),
    full_reduction_structure_axioms C f i → P C f i

def Integral : Prop := scheme_property_wrapper fun {E A} _ _ _ _ C _ {𝒳} f i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  i (genericPoint C.X) = genericPoint 𝒳 ∧ (∀ a, e (section_ring_hom f a) = algebraMap A C.field a) ∧
    (∀ U g h a, e (𝒳.presheaf.germ U _ g a) = restrict_embedding_to_smaller_subalgebra C i U h a) ∧ (∀ x φ, e φ ∈ stalk_image_subring x ↔ φ ∈ stalk_image_subring (i x)) ∧
      ∀ y, y ∈ Set.range i ↔ (f y).asIdeal = ⊥

def abelian_data : Prop := scheme_property_wrapper fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U : 𝒳 → 𝒳.Opens, (∀ y, y ∈ U y) → ∃ (n : ℕ)
  (y : Fin n → 𝒳), ∀ W : ValuationSubring C.field, smooth_proper_integral_curve.Over A W → ∃ j, ∀ h a, restrict_embedding_to_smaller_subalgebra C i (U (y j)) h a ∈ W

def irreducibility_height_bounds : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : smooth_proper_integral_curve E) (a : ℝ≥0) (σ : E →+* ℂ) (m n : ℕ)
  (s : Fin n → C.field) t c, Transcendental E t → to_function_integral C a σ m s t c = a * character_integral_power_mean σ m s t c

def valuation_subring_classification_extended_scheme_height_properties : Prop := ∀ (E : Type) [Field E] [NumberField E], (∀ (v : FinitePlace E) a, a ∈ bounded_degree_set v ↔ v a ≤ 1) ∧
  ∀ O : ValuationSubring E, O ≠ ⊤ ↔ ∃ v, bounded_degree_set v = O

def span_intersection_property : Prop := two_field_property_wrapper fun {E K L K'} _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (N : Fin n → Submodule (𝓞 E) K)
  (O : ValuationSubring L) (φ : K'), (∀ i, φ ∈ Submodule.span O (algebraMap K K' '' N i)) →
    φ ∈ Submodule.span O (algebraMap K K' '' (⨅ i, N i : Submodule (𝓞 E) K))

def index_type_resolution_approximation_system : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (n : ℕ)
  (s : Fin n → K), M.FG → LinearIndependent E s → (∀ j, s j ∈ M) → (M : Set K) ⊆ Submodule.span E (.range s) →
    index M s ≠ 0 ∧ ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, (β v).det ≠ 0 ∧
      Submodule.span (bounded_degree_set v) (.range fun i => ∑ j, β v i j • s j) = Submodule.span (bounded_degree_set v) (M : Set K)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧ ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) = Real.log (index M s)

def lattice_determinant_property : Prop := ∀ (E M : Type) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  [IsTorsionFree (𝓞 E) M] (n : ℕ) (ξ : Fin n → M), finrank (𝓞 E) M = n → LinearIndependent (𝓞 E) ξ →
    exterior_power_cokernel_card (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (.range ξ))

def boundedness_property : Prop := single_field_property_wrapper fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) φ, (∀ W : ValuationSubring K,
  smooth_proper_integral_curve.Over E W → φ • omega_tprod E m (D E K t) ∈ submodule_span_differential E m (W : Set K)) → lindelof_integral σ m φ t < ⊤

def norm_axiomatization_property : Prop := single_field_property_wrapper fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, character_integral_power_mean σ m s t (fun j => σ (c j)) = lindelof_integral σ m (∑ j, c j • s j) t) ∧
  (∀ c, character_integral_power_mean (ComplexEmbedding.conjugate σ) m s t (star c) = character_integral_power_mean σ m s t c) ∧
    (LinearIndependent E s → (∀ j, lindelof_integral σ m (s j) t < ⊤) → norm_structure_extended_scheme_height_properties m (character_integral_power_mean σ m s t))

def hermitian_invariant_properties : Prop := ∀ (m n : ℕ) (N : (Fin n → ℂ) → ℝ≥0∞), 0 < m → norm_structure_extended_scheme_height_properties m N → 0 < hermite_minimum_norm m N ∧ hermite_minimum_norm m N < ⊤ ∧
  (∀ a : ℝ≥0, 0 < a → hermite_minimum_norm m (fun c => a * N c) = a ^ (n * m / 2 : ℝ) * hermite_minimum_norm m N) ∧
  hermite_minimum_norm m (fun c => N (star c)) = hermite_minimum_norm m N ∧
  (∀ γ : Matrix (Fin n) (Fin n) ℂ, γ.det ≠ 0 → (∀ k, N (γ k) ≤ 1) → Real.log ‖γ.det‖ ≤ -Real.log (hermite_minimum_norm m N).toReal) ∧
  ∀ (L : Type) [Field L] (τ : L →+* ℂ), (∃ i : L, i ^ 2 = -1) → ∀ ε > (0 : ℝ), ∃ γ : Matrix (Fin n) (Fin n) L,
    γ.det ≠ 0 ∧ (∀ k, N (fun j => τ (γ k j)) ≤ 1) ∧ -Real.log (hermite_minimum_norm m N).toReal ≤ Real.log ‖τ γ.det‖ + ε

def bounded_height_number_field_structure : Prop := holds_for_all_number_field_extensions_field_extension_valuation fun E K _ _ _ _ => ∀ (M : Submodule (𝓞 E) K) (S T : Finset K),
  (M : Set K) ⊆ Submodule.span E (S : Set K) →
  (∀ φ ∈ M, ∀ W : ValuationSubring K, smooth_proper_integral_curve.Over (𝓞 E) W → ∃ e ∈ T, ∃ c ∈ W, φ = c * e) → M.FG

def tale_lift_condition {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (q : Ideal B) (b : A) : Prop := ∃ (B' : Type)
  (_ : CommRing B') (u : B →+* B') (v : quadric_ring b →+* B') (q' : Ideal B'), u.Etale ∧ v.Etale ∧
    u.comp (algebraMap A B) = v.comp (algebraMap A _) ∧ q'.IsPrime ∧ q'.comap u = q ∧
      ∀ j, v (Ideal.Quotient.mk _ (MvPolynomial.X j)) ∈ q'

def dedekind_derivation_predicate_schema (P : ∀ (A : Type) {A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A B] [Algebra A' B],
    Derivation A' B B → Ideal B → Prop) : Prop := ∀ (A A' B : Type) [CommRing A] [IsDedekindDomain A] [CommRing A']
  [CommRing B] [Algebra A A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B] [Algebra.Etale A A']
  (δ : Derivation A' B B) (q : Ideal B), q.IsPrime → derivation_formally_unramified δ → P A δ q

def derivation_ideal_divisibility : Prop := dedekind_derivation_predicate_schema fun A {_ B} _ _ _ _ _ δ q => ∀ b : A, b ≠ 0 → tale_lift_condition q b → (∀ x, δ x ∈ q) ∧
  ∀ a : A, (∃ s ∉ q, s * algebraMap A B a ∈ Ideal.span (.range δ)) ↔ ∃ c, algebraMap A B c ∉ q ∧ b ∣ c * a

def wit_polynomial_condition : Prop := dedekind_derivation_predicate_schema fun A {_ B} _ _ _ _ _ δ q => derivation_is_jacobian δ → (∀ x, δ x ∈ q) →
  (∃ c : A, c ≠ 0 ∧ algebraMap A B c ∈ Ideal.span (.range δ)) → ∀ π ∈ q.comap (algebraMap A B),
    π ∉ q.comap (algebraMap A B) ^ 2 → ∃ m, tale_lift_condition q (π ^ m)

def scheme_point_ideal_equivalence : Prop := ∀ (A : Type) [CommRing A] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (U : 𝒳.Opens)
  (hU : IsAffineOpen U) [Algebra A Γ(𝒳, U)] (y : U) (b : A), hU.fromSpec ≫ f = spec (algebraMap A Γ(𝒳, U)) →
    (etale_quadric_lift f y b ↔ tale_lift_condition (hU.primeIdealOf y).asIdeal b)

def graded_commutator_formula : Prop := ∀ (T 𝒳 : Scheme.{0}) [IsIntegral 𝒳] (f : 𝒳 ⟶ T) U U' θ θ' (y : 𝒳), derivation_condition_on_open f U θ →
  derivation_condition_on_open f U' θ' → y ∈ U → y ∈ U' → (∃ a, D (Base f) 𝒳.functionField a ≠ 0) → ∃ c, regular_and_invertible y c ∧ θ = c • θ'

def formal_smoothness_basic_open : Prop := scheme_property_wrapper fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U δ, good_parametrization_structure f U δ → ∀ y ∈ U,
  ((f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a)) ∧ ((f y).asIdeal = ⊥ → ∃ a, y ∈ 𝒳.basicOpen (δ a))

def injective_nonzero_galois_stable : Prop := scheme_property_wrapper fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of A))
  (P : PrimeSpectrum A), derivation_interpolation_data.derivative_region o = P → ∃ e : {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (derivation_interpolation_data.derivative_region p)).hom.FormallySmooth} ↪
    closed_point_data f P.asIdeal, ∀ p, derivation_interpolation_data.derivative_region (e p).1.1 = derivation_interpolation_data.derivative_region p.1

def height_one_localization_lift : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : smooth_proper_integral_curve E) (𝒳 : Scheme.{0})
  (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), patching_data_valuation_ring_core C f i →
    ∃ (𝒴 : Scheme.{0}) (g : 𝒴 ⟶ Spec (.of (modular_action_structure l))) (j : C.X ⟶ 𝒴)
      (e : closed_point_data f l.asIdeal ↪ closed_point_data g (IsLocalRing.maximalIdeal _)), patching_data_valuation_ring_core C g j ∧ ∀ q, (e q).1.2 = q.1.2

def main_conjecture_alias_extended_scheme_height_properties : Prop := valuation_subring_classification_extended_scheme_height_properties
def conjecture_implies_main_result : Prop := large_curve_properties_bundle → valuation_subring_classification_extended_scheme_height_properties → span_intersection_property
def alias_basic_axioms_prop : Prop := valuation_subring_classification_extended_scheme_height_properties → index_type_resolution_approximation_system
def conjecture_and_implies : Prop := valuation_subring_classification_extended_scheme_height_properties → index_type_resolution_approximation_system → lattice_determinant_property
def implies_fg_condition : Prop := large_curve_properties_bundle → bounded_height_number_field_structure
def hermitian_invariant_properties_alias : Prop := hermitian_invariant_properties
def implication_to_extended_scheme_height_properties_2 : Prop := large_curve_properties_bundle → boundedness_property
def prop_g_implication_root_continuation_monodromy : Prop := large_curve_properties_bundle → norm_axiomatization_property
def implication_to_extended_scheme_height_properties_4 : Prop := large_curve_properties_bundle → irreducibility_height_bounds
def scheme_point_ideal_equivalence_alias : Prop := scheme_point_ideal_equivalence
def implication_integral_to_extended_scheme_height_properties_2 : Prop := large_curve_properties_bundle → Integral → formal_smoothness_basic_open
def implies_scheme_function_field_main_construction_13 : Prop := large_curve_properties_bundle → Integral → formal_smoothness_basic_open → derivation_ideal_divisibility → wit_polynomial_condition → scheme_point_ideal_equivalence → derivation_existence_conjecture
def implies_to_main_conjecture_and_valuation_frame_5 : Prop := large_curve_properties_bundle → Integral → derivation_existence_conjecture → injective_nonzero_galois_stable
def implication_integral_to_extended_scheme_height_properties_4 : Prop := large_curve_properties_bundle → Integral → formal_smoothness_basic_open → graded_commutator_formula → height_one_localization_lift

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
