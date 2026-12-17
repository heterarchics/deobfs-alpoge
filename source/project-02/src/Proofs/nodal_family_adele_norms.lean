import Proofs.jacobian_formally_unramified

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory smooth_proper_integral_curve
open scoped ENNReal NNReal TensorProduct

def good_parametrization_structure {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), (∀ a, d a = δ a) ∧ derivation_is_jacobian d ∧ derivation_formally_unramified d

section
variable {E : Type} [Field E] (C : smooth_proper_integral_curve E)

def restrict_embedding_to_smaller_subalgebra {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom

structure full_reduction_structure_axioms {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) :
    Prop where
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  proper : IsProper f
  flat : Flat f
  reduced : GeometricallyReduced f
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ good_parametrization_structure f U δ

def monic_root_nondeg_deriv {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
    (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, good_parametrization_structure f U δ ∧ ∀ a, D E C.field (restrict_embedding_to_smaller_subalgebra C i U h a) = restrict_embedding_to_smaller_subalgebra C i U h (δ a) • ϑ

def patching_data_valuation_ring_core {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop :=
  full_reduction_structure_axioms C f i ∧ ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧
    ∀ U h ϑ, monic_root_nondeg_deriv C f i U h ϑ → ∃ a, ω = restrict_embedding_to_smaller_subalgebra C i U h a • omega_tprod E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a

def to_function_integral (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
    maps_to_approximation_maps q.1 t T ∧ ∀ j, maps_to_approximation_maps q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)

def adelic_infimum_product (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, to_function_integral C a σ m s t (γ k) ^ (m / 2 : ℝ)

variable [NumberField E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)

def differential_submodule : Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) := ⨅ (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
  (ϑ : Ω[C.field⁄E]) (_ : monic_root_nondeg_deriv C f i U h ϑ), .span (𝓞 E) (.range fun a => restrict_embedding_to_smaller_subalgebra C i U h a • omega_tprod E m ϑ)

structure base_change_fiber_data {n : ℕ} (ξ : Fin n → differential_submodule C f i m) (s : Fin n → C.field) (t : C.field) : Prop where
  rank : finrank (𝓞 E) (differential_submodule C f i m) = n
  independent : LinearIndependent (𝓞 E) ξ
  coordinate : Transcendental E t
  eq : ∀ j, (ξ j).1 = s j • omega_tprod E m (D E _ t)

end

def exterior_power_cokernel_card (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})

def arithmetic_log_ratio {E : Type} [Field E] [NumberField E] (C : smooth_proper_integral_curve E) {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C.X ⟶ 𝒳} {m n : ℕ} (a : ℝ≥0) (ξ : Fin n → differential_submodule C f i m) (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (exterior_power_cokernel_card (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (adelic_infimum_product C a σ m s t).toReal

def dvr_smooth_pullback_predicate (P : ∀ {E : Type} [Field E] [NumberField E] (C : smooth_proper_integral_curve E) {𝒳 : Scheme.{0}}
    (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C.X ⟶ 𝒳) (_ : ℕ), Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E]
  (C : smooth_proper_integral_curve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ), full_reduction_structure_axioms C f i → 0 < m →
    P C f i m

def good_section_axioms : Prop := dvr_smooth_pullback_predicate fun {E} _ _ C {𝒳} f i m =>
  (∀ U δ, good_parametrization_structure f U δ → U ≠ ⊥ → ∃ h, Function.Injective (restrict_embedding_to_smaller_subalgebra C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
    ∀ a, D E C.field (restrict_embedding_to_smaller_subalgebra C i U h a) = restrict_embedding_to_smaller_subalgebra C i U h (δ a) • ϑ) ∧
  (∀ ω, ω ∈ differential_submodule C f i m ↔ ∀ U h ϑ, monic_root_nondeg_deriv C f i U h ϑ → ∃ a, ω = restrict_embedding_to_smaller_subalgebra C i U h a • omega_tprod E m ϑ) ∧
  (∀ ω, ω ∈ differential_submodule C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ monic_root_nondeg_deriv C f i U h ϑ ∧ ω = restrict_embedding_to_smaller_subalgebra C i U h a • omega_tprod E m ϑ) ∧
  Module.Finite (𝓞 E) (differential_submodule C f i m) ∧ Submodule.span E (differential_submodule C f i m : Set _) = C.submodule_infimum_outside_set ∅ m

def height_comparison_axioms : Prop := dvr_smooth_pullback_predicate fun {E} _ _ C _ f i m =>
  (∀ t, Transcendental E t → ∃ (n : ℕ) (ξ : Fin n → differential_submodule C f i m) (s : Fin n → C.field), base_change_fiber_data C f i m ξ s t) ∧
  ∀ (n : ℕ) (ξ : Fin n → differential_submodule C f i m) s t (a : ℝ≥0), base_change_fiber_data C f i m ξ s t → 0 < a →
    exterior_power_cokernel_card (𝓞 E) ξ ≠ 0 ∧ exterior_power_cokernel_card (𝓞 E) ξ = Nat.card (differential_submodule C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) ∧
    (∀ σ, 0 < adelic_infimum_product C a σ m s t ∧ adelic_infimum_product C a σ m s t < ⊤ ∧
      ∀ c ≠ 0, 0 < to_function_integral C a σ m s t c ∧ to_function_integral C a σ m s t c < ⊤) ∧
    (∀ σ (c : Fin n → E), to_function_integral C a σ m s t (fun j => σ (c j)) = a * C.top_val σ m (∑ j, c j • s j) t) ∧
    ∀ (index_map_2 : Fin n → differential_submodule C f i m) s' t', base_change_fiber_data C f i m index_map_2 s' t' →
      arithmetic_log_ratio C 1 index_map_2 s' t' = arithmetic_log_ratio C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)

abbrev quadric_ring {A : Type} [CommRing A] (b : A) : Type := quotient_by_polynomial (.X 0 * .X 1 - .C b)

def etale_quadric_lift {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (quadric_ring b))) (z : Y), Etale u ∧ Etale v ∧
    u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal

section
variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

def prime_power_etale_condition (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ etale_quadric_lift f y (π ^ m)

def closed_point_data [P.IsPrime] : Type := {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
  q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ prime_power_etale_condition f P (q.1 (IsLocalRing.closedPoint _)) q.2}

end

def derivation_existence_conjecture : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : smooth_proper_integral_curve E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), full_reduction_structure_axioms C f i →
    (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, prime_power_etale_condition f (f y).asIdeal y m) ∧
      ∀ m, prime_power_etale_condition f (f y).asIdeal y m → 0 < m ∧ (∀ m', prime_power_etale_condition f (f y).asIdeal y m' → m' = m) ∧
        ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → etale_quadric_lift f y (π ^ m)) ∧
    Finite (Σ P : PrimeSpectrum A, closed_point_data f P.asIdeal)

section
variable {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

abbrev modular_action_structure : Type := (l.valuation F).valuationSubring

def scale_selection : ℕ∞ := ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (modular_action_structure l))) (i : C.X ⟶ 𝒳) (_ : full_reduction_structure_axioms C f i),
  ENat.card (closed_point_data f (IsLocalRing.maximalIdeal _))

def valuation_subring_ring_hom_quadratic_adjoin_valuation (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)

def power_ring_hom : ℝ := sInf (insert (2 * C.genus_2 - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (modular_action_structure l)))
  (i : C.X ⟶ 𝒳), full_reduction_structure_axioms C f i ∧ r = valuation_subring_ring_hom_quadratic_adjoin_valuation C.genus_2 (∑ᶠ q : closed_point_data f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})

def fiber_multiplicity_lower_bound_exists (m : ℕ) : Prop := ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (modular_action_structure l))) (i : C.X ⟶ 𝒳),
  patching_data_valuation_ring_core C f i ∧ ∀ q : closed_point_data f (IsLocalRing.maximalIdeal _), m ≤ q.1.2

def weighted_log_norm_sum_extended_scheme_height_properties {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ := ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
  ∑ᶠ q : closed_point_data f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)

end

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
