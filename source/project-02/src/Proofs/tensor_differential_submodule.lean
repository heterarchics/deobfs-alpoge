import Proofs.spectrum_bound_statements

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def omega_tprod (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω

def submodule_span_differential (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

variable {k m} in
def valuation_subring_condition_field_extension_valuation (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • omega_tprod k m (u⁻¹ • D k K u)

end

def maps_to_approximation_maps {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)

def submodule_infimum_outside_set (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, submodule_span_differential F m (stalk_image_subring y)

def top_val (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ maps_to_approximation_maps q.1 t T ∧ maps_to_approximation_maps q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)

variable {C}

def ideal_scaling_condition (x : C.pointed_stalk_hom) (t : C.field) : Prop := ∀ f, integral_element_at_point x.sequence_term f ↔ ∃ a ∈ stalk_image_subring x.sequence_term, f = t * a

def periodic_function_structure (x : C.pointed_stalk_hom) (T : Set C.X) (m : ℕ) (t s : C.field) (a : F) : Prop :=
  s • omega_tprod F m (D F _ t) ∈ C.submodule_infimum_outside_set T m ∧ integral_element_at_point x.sequence_term (s - algebraMap F _ a) ∧ a ≠ 0

def height_bound_inequality_field_extension_valuation [NumberField F] (x : C.pointed_stalk_hom) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)
  (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field) (a' : FinitePlace F → F),
  ideal_scaling_condition x t → (∀ v, periodic_function_structure x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.top_val σ m (s v) t ≤ 1) →
  (∀ v, periodic_function_structure x T m t (s' v) (a' v) ∧ valuation_subring_condition_field_extension_valuation (s' v • omega_tprod F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def scheme_pullback_condition {E : Type} [Field E] [Algebra F E] {C' : smooth_proper_integral_curve E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

def uniform_height_bound_field_extension_valuation_2 (g n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ P.C.X) (x' : C'.pointed_stalk_hom) S,
  finrank ℚ F ≤ r → P.C.genus_2 = g → P.Δ.card = n → P.frame_degree = n → scheme_pullback_condition p → p x'.sequence_term = P.x.sequence_term →
  P.good_outside_finset S → ∀ m : ℕ, 0 < m → height_bound_inequality_field_extension_valuation x' (p ⁻¹' P.Δ) m (m * finrank F E * bound S a b B)

def transcendental_periodicity_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (m : ℕ),
  (∀ x : C.pointed_stalk_hom, ∃ t, ideal_scaling_condition x t ∧ Transcendental F t) ∧ ∀ t : C.field, Transcendental F t →
    (Function.Bijective fun s : C.field => s • omega_tprod F m (D F _ t)) ∧ ∀ (σ : F →+* ℂ) (s s' t' : C.field), 0 < m →
      s • omega_tprod F m (D F _ t) = s' • omega_tprod F m (D F _ t') → C.top_val σ m s t = C.top_val σ m s' t'

def base_change_compatibility_condition : Prop := ∀ (F E : Type) [Field F] [PerfectField F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : smooth_proper_integral_curve F), (∃ (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X), scheme_pullback_condition p) ∧ ∀ (C' : smooth_proper_integral_curve E)
    (p : C'.X ⟶ C.X), scheme_pullback_condition p → C'.genus_2 = C.genus_2 ∧ ∃ e : C.pointed_stalk_hom → C'.pointed_stalk_hom,
      (∀ x, p ⁻¹' {x.sequence_term} = {(e x).sequence_term}) ∧ ∀ x j, place_order_condition x j → ∃ j', place_order_condition (e x) j' ∧
        valuation_adjoin_subalgebra j' = cast_succ_2 (valuation_adjoin_subalgebra j) E ∧ ∀ y χ χ', is_homogeneous_value j y χ → (is_homogeneous_value j' (e y) χ' ↔
          ∀ (c : valuation_adjoin_subalgebra j) (c' : valuation_adjoin_subalgebra j'), c'.1 = c.1.map (algebraMap F E) → χ' c' = algebraMap F E (χ c))

def height_equality_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) j (n m : ℕ)
  (y : Fin n → C.pointed_stalk_hom) (χ : Fin n → valuation_adjoin_subalgebra j →ₐ[F] F) (h : ℝ), place_order_condition x j → 0 < m →
  (∀ i, is_homogeneous_value j (y i) (χ i)) → (height_bound_inequality_field_extension_valuation x (.range fun i => (y i).sequence_term) m h ↔ height_bound_condition_height_bound_conjectures_3 m χ h)

def counting_function_equivalence : Prop := ∀ (g r : ℕ) (a b B : ℝ), (uniform_height_bound_field_extension_valuation_2 g 0 r a b B ↔ height_bound_property_field_extension_valuation g r a b B) ∧
  ∀ n, uniform_height_bound_field_extension_valuation_2 g n r (1 + a) (1 + a) B ↔ extension_character_bound_statement g n r a B

end bounded_height_framework.smooth_proper_integral_curve
