import Proofs.tensor_differential_submodule
import Proofs.field_extension_valuation_structure

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open LaurentSeries (derivative)
open scoped LaurentSeries TensorProduct ENNReal

section
variable {k : Type} (K : Type) [Field k] [Field K] [Algebra k K]

abbrev padic_norm_bounds (σ : k →+* ℂ) : Type := {χ : K →+* ℂ // χ.comp (algebraMap k K) = σ}

variable {K} in
def lindelof_integral (σ : k →+* ℂ) (m : ℕ) (s t : K) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : padic_norm_bounds K σ // χ.1 t = T}, ‖χ.1.1 s‖ₑ ^ (2 / m : ℝ)

end

def holds_for_all_number_field_extensions_field_extension_valuation (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], purely_transcendental F K → P F K

def holds_for_all_j_with_root (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : K →ₐ[F] F⸨X⸩) (_ : K) (_ : ℕ),
    Prop) : Prop := holds_for_all_number_field_extensions_field_extension_valuation fun F K _ _ _ _ => ∀ (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ), (∃ z, (j z).order = 1) →
  Transcendental F t → 0 < m → P j t m

def tower_solution : Prop := holds_for_all_number_field_extensions_field_extension_valuation fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t y u d : K) (χ₀ : padic_norm_bounds K σ),
  Transcendental F t → IntermediateField.adjoin F {t, y} = ⊤ → D F K u = d • D F K t →
  ∃ (U V : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧ DifferentiableOn ℂ f U ∧
    (∀ χ : padic_norm_bounds K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 u = f (χ.1 t) ∧ χ.1 d = deriv f (χ.1 t)) ∧
      ∀ z ∈ U, (∀ p : Polynomial F, p.eval₂ σ z = 0 → p = 0) → ∃ χ : padic_norm_bounds K σ, χ.1 t = z ∧ χ.1 y ∈ V

def root_continuation_monodromy : Prop := holds_for_all_number_field_extensions_field_extension_valuation fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t u s d : K), Transcendental F t → d ≠ 0 →
  D F K u = d • D F K t → ∃ (M : ℕ → Set ℂ) (f f' h : ℕ → ℂ → ℂ) (e : padic_norm_bounds K σ ≃ Σ n, M n),
    (∀ n, MeasurableSet (M n) ∧ Set.InjOn (f n) (M n) ∧ ContinuousOn (h n) (M n) ∧ ContinuousOn (f' n) (M n) ∧
      ∀ z ∈ M n, HasDerivAt (f n) (f' n z) z) ∧ ∀ χ, χ.1 t = (e χ).2 ∧ χ.1 u = f (e χ).1 (e χ).2 ∧
        χ.1 d = f' (e χ).1 (e χ).2 ∧ χ.1 s = h (e χ).1 (e χ).2

def lindelof_scaling_identity : Prop := holds_for_all_number_field_extensions_field_extension_valuation fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (m : ℕ) (t u s d : K), 0 < m →
  Transcendental F t → D F K u = d • D F K t → lindelof_integral σ m s u = lindelof_integral σ m (s * d ^ m) t

def lindelof_matches_concrete_definition : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (σ : F →+* ℂ) (m : ℕ)
  (s t : C.field), C.top_val σ m s t = lindelof_integral σ m s t

def power_lift_condition : Prop := holds_for_perfect_base fun k K _ _ _ => ∀ (t : K) (m : ℕ), transcendental_separable_field_extension_valuation k t →
  (Function.Bijective fun s : K => s • omega_tprod k m (D k K t)) ∧
    ∀ d : Fin m → K, (tprod K fun i => d i • D k K t) = (∏ i, d i) • omega_tprod k m (D k K t)

def chain_of_boxes : Prop := holds_for_all_j_with_root fun {F K} _ _ _ _ j t _ => derivative F (j t) ≠ 0 ∧
  ∀ u d : K, D F K u = d • D F K t ↔ derivative F (j u) = j d * derivative F (j t)

def lindelof_complex_bound : Prop := holds_for_all_j_with_root fun {F K} _ _ _ _ j t m => ∀ (σ : F →+* ℂ) (s : K),
  complex_integral_derivative_condition m (valuation_adjoin_subalgebra j) (j s * derivative F (j t) ^ m) σ ↔ lindelof_integral σ m s t ≤ 1

def lindelof_absolute_value_equivalence : Prop := holds_for_all_j_with_root fun {F K} _ _ _ _ j t m => ∀ (v : AbsoluteValue F ℝ) (s : K),
  integer_valued_on_kernel m (valuation_adjoin_subalgebra j) (j s * derivative F (j t) ^ m) v ↔ valuation_subring_condition_field_extension_valuation (s • omega_tprod F m (D F K t)) v

def valuation_subring_membership_via_derivation : Prop := holds_for_perfect_base fun k K _ _ _ => ∀ (A : Subalgebra k K) (W : ValuationSubring K), dedekind_fraction_ring_structure A →
  (A : Set K) ⊆ W → ∃ z ∈ A, transcendental_separable_field_extension_valuation k z ∧ ∀ (m : ℕ) (s : K),
    s • omega_tprod k m (D k K z) ∈ submodule_span_differential k m (W : Set K) ↔ s ∈ W

def algebraic_dependence_pair : Prop := holds_for_all_j_with_root fun {F K} _ _ _ _ j t m => ∀ s : K,
  s • omega_tprod F m (D F K t) ∈ submodule_span_differential F m {f | 0 ≤ (j f).order} ↔ ∀ n < 0, (j s * derivative F (j t) ^ m).coeff n = 0

def valuation_characterization_via_embeddings : Prop := holds_for_all_j_with_root fun {F K} _ _ _ _ j t m => ∀ (n : ℕ) (χ : Fin n → valuation_adjoin_subalgebra j →ₐ[F] F)
  (P : Fin n → ValuationSubring K), (∀ i, Over F (P i) ∧ ∀ f (c : valuation_adjoin_subalgebra j), j f = c.1 →
    (P i).valuation (f - algebraMap F K (χ i c)) < 1) → ∀ η, bounded_coefficient_condition_height_bound_conjectures_3 m χ η ↔ ∃ s, η = j s * derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • omega_tprod F m (D F K t) ∈ submodule_span_differential F m (W : Set K)

def order_and_coefficient_characterization : Prop := ∀ (F : Type) [Field F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) j, place_order_condition x j →
  (∀ t, ideal_scaling_condition x t ↔ (j t).order = 1) ∧
    ∀ s a, integral_element_at_point x.sequence_term (s - algebraMap F _ a) ↔ 0 ≤ (j s).order ∧ (j s).coeff 0 = a

def transcendental_adjoin_preservation : Prop := induction_on_field_towers fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ φ : K, Transcendental k φ →
  convex_closure k' (algebraMap K K' φ) = Algebra.adjoin k' (algebraMap K K' '' convex_closure k φ)

def valuation_order_extension_property : Prop := induction_on_field_towers fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ j : K →ₐ[k] k⸨X⸩,
  (∃ z, (j z).order = 1) → ∃ j' : K' →ₐ[k'] k'⸨X⸩, (∀ f, j' (algebraMap K K' f) = (j f).map (algebraMap k k')) ∧
    valuation_adjoin_subalgebra j' = cast_succ_2 (valuation_adjoin_subalgebra j) k' ∧ ∀ W : ValuationSubring K',
      (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) → ∀ f, f ∈ W ↔ 0 ≤ (j' f).order

def intermediate_field_morphism_lifting : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : smooth_proper_integral_curve F) (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X), scheme_pullback_condition p → ∃ i : C.field →+* C'.field,
    (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) ∧ IntermediateField.adjoin E (Set.range i) = ⊤ ∧
      ∀ y f, (i f ∈ stalk_image_subring y ↔ f ∈ stalk_image_subring (p y)) ∧ (integral_element_at_point y (i f) ↔ integral_element_at_point (p y) f)

def pair_cardinality_injectivity : Prop := ∀ (F : Type) [Field F] (P : Pair F) (n : ℕ),
  Function.Injective (pointed_stalk_hom.sequence_term (C := P.C)) ∧ (P.Δ.card = n ∧ P.frame_degree = n ↔
    ∃ y : Fin n → P.C.pointed_stalk_hom, Function.Injective y ∧ (P.Δ : Set P.C.X) = .range fun i => (y i).sequence_term)

end bounded_height_framework.smooth_proper_integral_curve
