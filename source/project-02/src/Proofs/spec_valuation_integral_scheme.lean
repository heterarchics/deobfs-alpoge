import Proofs.compatible_derivations

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
namespace derivation_interpolation_data

section
variable {X T : Scheme.{0}} {L : Type} [Field L]

abbrev derivative_region (p : Spec (.of L) ⟶ X) : X := p (IsLocalRing.closedPoint L)

def stalk_value_at_closed_point (t : Spec (.of L) ⟶ T) {V : T.Opens} (g : Γ(T, V)) (z : L) : Prop :=
  ∃ h : derivative_region t ∈ V, Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) = z

variable [IsIntegral X]

def generic_point_to_integral_scheme (X : Scheme.{0}) [IsIntegral X] : Spec (.of X.functionField) ⟶ X := X.fromSpecStalk (genericPoint X)

def is_expressible_over_set (U : X.Opens) (f : X.functionField) : Prop := ∀ z ∈ U, f ∈ stalk_image_subring z

def equivariant_lift_condition (π : X ⟶ T) {V : T.Opens} (g : Γ(T, V)) (f : X.functionField) : Prop :=
  ∃ h : genericPoint X ∈ π ⁻¹ᵁ V, X.presheaf.germ _ _ h (π.app V g) = f

def frame_condition_D (p : Spec (.of L) ⟶ X) (b : Set L) (U : X.Opens) (S : Set X.functionField) : Prop :=
  derivative_region p ∈ U ∧ ∀ f ∈ S, ∃ z ∈ b, stalk_eval_at_point p f z

end

def valuation_ring_axioms_integral_scheme : Prop := ∀ (X : Scheme.{0}) [IsIntegral X], (∀ f : X.functionField, IsOpen {z | f ∈ stalk_image_subring z} ∧
  IsOpen {z | regular_and_invertible z f} ∧ ∀ z, f ∈ stalk_image_subring z → (regular_and_invertible z f ↔ ¬ integral_element_at_point z f)) ∧
  (∀ y z : X, z ⤳ y → stalk_image_subring y ≤ stalk_image_subring z) ∧ ∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)), ∀ z ∈ U,
    X.presheaf.germ U _ h a ∈ stalk_image_subring z ∧ (regular_and_invertible z (X.presheaf.germ U _ h a) ↔ z ∈ X.basicOpen a)

def evaluation_at_maximal_ideal : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (p : Spec (.of L) ⟶ X),
  (∃ φ : stalk_image_subring (derivative_region p) →+* L, (∀ f z, stalk_eval_at_point p f z ↔ ∃ h, φ ⟨f, h⟩ = z) ∧ ∀ f, φ f ≠ 0 ↔ regular_and_invertible (derivative_region p) f.1) ∧
  (∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)) z, derivative_region p ∈ U →
    (stalk_eval_at_point p (X.presheaf.germ U _ h a) z ↔ stalk_value_at_closed_point p a z)) ∧ ∀ (L' : Type) [Field L'] (σ : L →+* L'),
      derivative_region (spec σ ≫ p) = derivative_region p ∧ ∀ f z', stalk_eval_at_point (spec σ ≫ p) f z' ↔ ∃ z, stalk_eval_at_point p f z ∧ σ z = z'

def affine_open_valuation_axioms : Prop := ∀ (T : Scheme.{0}) (V : T.Opens) (L : Type) [Field L], (∀ t : Spec (.of L) ⟶ T,
  (derivative_region t ∈ V → ∃ φ : Γ(T, V) →+* L, ∀ g, (∀ z, stalk_value_at_closed_point t g z ↔ φ g = z) ∧ (φ g ≠ 0 ↔ derivative_region t ∈ T.basicOpen g)) ∧
  (∀ (L' : Type) [Field L'] (σ : L →+* L') (g : Γ(T, V)) z, stalk_value_at_closed_point t g z → stalk_value_at_closed_point (spec σ ≫ t) g (σ z)) ∧
    ∀ (T' : Scheme.{0}) (π : T ⟶ T') (V' : T'.Opens) (h : V ≤ π ⁻¹ᵁ V') (g : Γ(T', V')) z, derivative_region t ∈ V →
      (stalk_value_at_closed_point t (π.appLE V' V h g) z ↔ stalk_value_at_closed_point (t ≫ π) g z)) ∧
  (IsAffineOpen V → ∀ φ : Γ(T, V) →+* L, ∃! t : Spec (.of L) ⟶ T, ∀ g, stalk_value_at_closed_point t g (φ g))

def ultrafilter_limit_valuation_axioms : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] [CompactSpace X] (𝒰 : Ultrafilter ℕ) (L : ℕ → Type)
  [∀ k, Field (L k)] (Ω : Type) [Field Ω] (ℓ : (∀ k, L k) →+* Ω) (p : ∀ k, Spec (.of (L k)) ⟶ X), ultraproduct_ring_homomorphism 𝒰 ℓ →
    ∃ q : Spec (.of Ω) ⟶ X, (∀ U : X.Opens, derivative_region q ∈ U → ∀ᶠ k in 𝒰, derivative_region (p k) ∈ U) ∧
      ∀ f z, stalk_eval_at_point q f z → ∃ w, ℓ w = z ∧ ∀ᶠ k in 𝒰, stalk_eval_at_point (p k) f (w k)

def bivariate_eval_subalgebra : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (L : Type) [Field L]
  (p : Spec (.of L) ⟶ X) (O : ValuationSubring L), (∀ n : ℕ, (n : L)⁻¹ ∈ O) →
    ∃ y, derivative_region p ⤳ y ∧ ∀ f ∈ stalk_image_subring y, ∃ z ∈ O, stalk_eval_at_point p f z

def finite_cover_specialization_bound : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (ι : Type) [Finite ι]
  (U : ι → X.Opens) (S : ι → Set X.functionField), ⨆ i, U i = ⊤ → (∀ i, (S i).Finite ∧ ∀ f ∈ S i, is_expressible_over_set (U i) f) →
    ∃ N, ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ X) (β : ℕ+ → Set L), norm_structure_extended_scheme_height_properties β → ∃ i, frame_condition_D p (β N) (U i) (S i)

def function_field_decomposition : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] (π : X ⟶ T) (b : T ⟶ Spec (.of ℚ)) [IsSeparated b]
  (U : X.Opens) (V : T.Opens) (f : X.functionField), IsAffineOpen U → IsAffineOpen V → genericPoint X ∈ U ⊓ π ⁻¹ᵁ V →
  is_expressible_over_set (U ⊓ π ⁻¹ᵁ V) f → ∃ (n : ℕ) (a g' : Fin n → X.functionField) (g : Fin n → Γ(T, V)),
    (∀ j, is_expressible_over_set U (a j) ∧ equivariant_lift_condition π (g j) (g' j)) ∧ f = ∑ j, a j * g' j

def double_cover_specialization_property : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (ι κ : Type) [Finite ι] [Finite κ] (W : ι → Φ.X.Opens) (V : ι → Φ.T.Opens)
  (U : κ → Φ.X.Opens) (S : ι → Set Φ.X.functionField) (S' : ι → κ → Set Φ.X.functionField), ⨆ i, W i = ⊤ → ⨆ j,
    U j = ⊤ →
  (∀ i, W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧ (S i).Finite ∧ ∀ f ∈ S i, is_expressible_over_set (W i) f) →
  (∀ i j, IsAffineOpen (U j) ∧ (S' i j).Finite ∧ ∀ f ∈ S' i j, is_expressible_over_set (U j ⊓ Φ.π ⁻¹ᵁ V i) f) →
    ∃ N, ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ Φ.X) (β : ℕ+ → Set E), norm_structure_extended_scheme_height_properties β → ∃ i, frame_condition_D p (β N) (W i)
      (S i) ∧
      ∀ (L : Type) [Field L] (σ : E →+* L) (q : Spec (.of L) ⟶ Φ.X) (β' : ℕ+ → Set L), norm_structure_extended_scheme_height_properties β' →
        (∀ M, Set.MapsTo σ (β M) (β' M)) → q ≫ Φ.π = spec σ ≫ p ≫ Φ.π → ∃ j, frame_condition_D q (β' N) (U j) (S' i j)

def iterative_approximation_estimates : Prop := ∀ (Y X : Scheme.{0}) [IsIntegral Y] [IsIntegral X] (i : Y ⟶ X),
  derivative_region (generic_point_to_integral_scheme Y ≫ i) = i (genericPoint Y) ∧ ∀ z : Y, ∀ f ∈ stalk_image_subring (i z), ∃ f', stalk_eval_at_point (generic_point_to_integral_scheme Y ≫ i) f f' ∧
    f' ∈ stalk_image_subring z ∧ (regular_and_invertible z f' ↔ regular_and_invertible (i z) f) ∧
      ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ Y) a, derivative_region p = z → (stalk_eval_at_point (p ≫ i) f a ↔ stalk_eval_at_point p f' a)

def curve_over_field_axiom : Prop := ∀ (F : Type) [Field F] (C : smooth_proper_integral_curve F),
    generic_point_to_integral_scheme C.X ≫ C.hom = spec (algebraMap F C.field) ∧
  (∀ a z, algebraMap F C.field a ∈ stalk_image_subring z) ∧
    ∀ (x : C.pointed_stalk_hom) f a, stalk_eval_at_point x.1 f a ↔ integral_element_at_point x.sequence_term (f - algebraMap F _ a)

def affine_open_subalgebra_finite_gen : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : smooth_proper_integral_curve F) (U : C.X.Opens)
  (B : Subalgebra F C.field), IsAffineOpen U → (B : Set C.field) = degree_submodule U → dedekind_fraction_ring_structure B

def transcendental_derivative_relation : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) τ,
    ideal_scaling_condition x τ →
  Transcendental F τ ∧ τ ∈ stalk_image_subring x.sequence_term ∧ ∀ f ∈ stalk_image_subring x.sequence_term, ∃ e ∈ stalk_image_subring x.sequence_term,
    D F _ f = e • D F _ τ

def smooth_relative_dim1_implies_geometrically_integral : Prop := ∀ (X T : Scheme.{0}) (π : X ⟶ T) [SmoothOfRelativeDimension 1 π]
    [GeometricallyConnected π],
  GeometricallyIntegral π

def multivariate_polynomial_degree_scaling : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (C : smooth_proper_integral_curve F) (C' : smooth_proper_integral_curve E) (p : C'.X ⟶ C.X) (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
  scheme_pullback_condition p → quadratic_extension_data n z G → ∃ (z' : Fin 2 → C'.field) (G' : MvPolynomial (Fin 2) E),
    quadratic_extension_data n z' G' ∧ sum_log_height_coefficients G' = finrank F E * sum_log_height_coefficients G

def scale_params : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : smooth_proper_integral_curve E) (x : C.pointed_stalk_hom) T (m N : ℕ) (h : ℝ) τ
  (s : InfinitePlace E → C.field) (α : InfinitePlace E → E) (s' : FinitePlace E → C.field) (α' : FinitePlace E → E)
  (A : InfinitePlace E → ℝ), 0 < m → 0 < N → height_bound_inequality_field_extension_valuation x T m h → ideal_scaling_condition x τ → (Set.range α').Finite →
  (∀ v, periodic_function_structure x T m τ (s v) (α v) ∧ 1 ≤ A v ∧
    ∀ σ, InfinitePlace.mk σ = v → lindelof_integral σ m (s v) τ ≤ ENNReal.ofReal (A v)) →
  (∀ v, periodic_function_structure x T m τ (s' v) (α' v) ∧ valuation_subring_condition_field_extension_valuation (((N : C.field) * s' v) • omega_tprod E m (D E _ τ)) v.1) →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) ≤
      h + m * ∑ v : InfinitePlace E, v.mult * Real.log (2 * A v) + finrank ℚ E * Real.log N

def auxiliary_specialization_data_existence {E : Type} [Field E] [NumberField E] {C : smooth_proper_integral_curve E} (x : C.pointed_stalk_hom) {n n' : ℕ} (a : Fin n → E)
    (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E) (Y : Set (C.field × E))
  (Z : Finset (C.field × C.field × E)), ideal_scaling_condition x τ ∧ l ≠ 0 ∧ Y.Finite ∧ (∀ y ∈ Y, periodic_function_structure x ∅ m τ y.1 y.2) ∧
    Z.card ≤ M ∧ (∀ z ∈ Z, schwarz_condition τ M H z) ∧ ∀ β : ℕ+ → Set E, norm_structure_extended_scheme_height_properties β → ∃ y ∈ Y,
      (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧ ∀ β' : ℕ+ → Set C.field, norm_structure_extended_scheme_height_properties β' →
        (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) → ∃ z ∈ Z, tendsto_cubic_bound (β' N) m y.1 z

def log_height_infinite_place_bound : Prop := ∀ (m k M : ℕ) (N : ℕ+) (δ : ℝ), 0 < m → 0 < δ → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : smooth_proper_integral_curve E) (x : C.pointed_stalk_hom) (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 → 0 ≤ H →
  auxiliary_specialization_data_existence x a b m k M N H → height_bound_inequality_field_extension_valuation x ∅ m h → m * (logHeight a - logHeight b) ≤ k * h + δ * H + c * finrank ℚ E

def weight_function_structure {F : Type} [Field F] (C : smooth_proper_integral_curve F) (t : C.field) (c : C.X →
    C.field) : Prop := Transcendental F t ∧
  ∀ y, c y ≠ 0 ∧ ∀ s : C.field, s • D F _ t ∈ kaehler_submodule_span_bounded_height_framework F (stalk_image_subring y : Set C.field) ↔ s / c y ∈ stalk_image_subring y

def positive_power_ideal_membership : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) t c, weight_function_structure C t c →
  0 < C.genus_2 → ∀ y, ∃ m > 0, ∃ s, (∀ z, s / c z ^ m ∈ stalk_image_subring z) ∧ regular_and_invertible y (s / c y ^ m)

def nonvanishing_derivative_local_trivialization : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F), ∃ t c, weight_function_structure C t c ∧
  D (Base C.hom) C.field t ≠ 0 ∧
    ∀ y, ∃ U e, y ∈ U ∧ derivation_condition_on_open C.hom U (e • D (Base C.hom) C.field t) ∧ ∀ z ∈ U, regular_and_invertible z (e / c z)

end derivation_interpolation_data

namespace geometric_setup_field_extension_valuation
open derivation_interpolation_data
variable (Φ : geometric_setup_field_extension_valuation)

abbrev K : Type := Φ.X.functionField

def power_condition (c f e : Φ.K) : Prop := D (Base Φ.π) Φ.K f = (e * c) • Φ.θ

def slope_condition (z : Φ.X) : Prop := ∃ f ∈ stalk_image_subring z, ∃ e, Φ.power_condition (Φ.c z) f e ∧ regular_and_invertible z e

def fiber_slope_condition (τ : Φ.T) : Prop := ∀ z, Φ.π z = τ → Φ.slope_condition z

structure affine_cover_pair where
  U : Φ.X.Opens
  V : Φ.T.Opens
  le : U ≤ Φ.π ⁻¹ᵁ V
  mem : genericPoint Φ.X ∈ U
  affine : IsAffineOpen U
  is_affine_open_3 : IsAffineOpen V

def affine_cover_pair.A {Φ : geometric_setup_field_extension_valuation} (P : Φ.affine_cover_pair) : Type := Γ(Φ.T, P.V)

def affine_cover_pair.B {Φ : geometric_setup_field_extension_valuation} (P : Φ.affine_cover_pair) : Type := Γ(Φ.X, P.U)

instance (P : Φ.affine_cover_pair) : CommRing P.A := inferInstanceAs (CommRing Γ(Φ.T, P.V))
instance (P : Φ.affine_cover_pair) : CommRing P.B := inferInstanceAs (CommRing Γ(Φ.X, P.U))
instance (P : Φ.affine_cover_pair) : Algebra P.A P.B := (Φ.π.appLE P.V P.U P.le).hom.toAlgebra

def affine_cover_pair.ι {Φ : geometric_setup_field_extension_valuation} (P : Φ.affine_cover_pair) : P.B →+* Φ.K := (Φ.X.presheaf.germ P.U _ P.mem).hom

structure reduction_problem_data extends Φ.affine_cover_pair where
  e : Φ.K
  δ : Derivation toaffine_cover_pair.A toaffine_cover_pair.B toaffine_cover_pair.B
  derivation_is_jacobian_2 : derivation_is_jacobian δ
  nodal : derivation_formally_unramified δ
  slope : ∀ a, Φ.power_condition e (toaffine_cover_pair.ι a) (toaffine_cover_pair.ι (δ a))
  unit : ∀ z ∈ U, regular_and_invertible z (e / Φ.c z)

theorem elim_2 (y : Φ.X) : ∃ χ : Φ.reduction_problem_data, y ∈ χ.U := by
  obtain ⟨U, e, mem, ⟨V, h, g, a, a', δ, d, n, s⟩, u⟩ := Φ.local_deriv_bound y
  exact ⟨⟨⟨U, V, h, g, a, a'⟩, e, δ, d, n, fun a => (s a).trans (mul_smul _ _ _).symm, u⟩, mem⟩

structure finite_derivation_data extends Φ.reduction_problem_data where
  n : ℕ
  u : Fin n → toaffine_cover_pair.B
  γ : Fin n → Fin n → toaffine_cover_pair.B
  g : Set toaffine_cover_pair.A
  h : toaffine_cover_pair.A → Fin n → toaffine_cover_pair.B
  finite : g.Finite
  eq : ∀ l, u l = ∑ l', γ l l' * δ (u l')
  eq' : ∀ a ∈ g, algebraMap _ _ a = ∑ l, h a l * δ (u l)
  smooth : ∀ τ ∈ V, Φ.fiber_slope_condition τ ↔ ∃ a ∈ g, τ ∈ Φ.T.basicOpen (U := V) a

def finite_derivation_data.section_space_on_open {Φ : geometric_setup_field_extension_valuation} (P : Φ.finite_derivation_data) : Set Φ.K :=
  P.ι '' (Set.range P.u ∪ Set.range (Function.uncurry P.γ) ∪ Set.image2 P.h P.g Set.univ)

structure pullback_context (E : Type) [Field E] : Type 1 where
  C : smooth_proper_integral_curve E
  t : Spec (.of E) ⟶ Φ.T
  i : C.X ⟶ Φ.X
  isPullback : IsPullback i C.hom Φ.π t

variable {Φ} {E : Type} [Field E] (φ : Φ.pullback_context E)

abbrev pullback_context.q : Spec (.of φ.C.field) ⟶ Φ.X := generic_point_to_integral_scheme φ.C.X ≫ φ.i

def pullback_context.chart_satisfies_condition (P : Φ.affine_cover_pair) (t : P.A →+* E) (ρ : P.B →+* φ.C.field) : Prop :=
  derivative_region φ.q ∈ P.U ∧ (∀ g, stalk_value_at_closed_point φ.t (V := P.V) g (t g)) ∧ ∀ a, stalk_eval_at_point φ.q (P.ι a) (ρ a)

def pullback_context.period_matrix_structure (ϑ : Ω[φ.C.field⁄E]) : Prop := ϑ ≠ 0 ∧ ∀ f e f' e', Φ.power_condition (Φ.c (derivative_region φ.q)) f e → stalk_eval_at_point φ.q f f' →
  stalk_eval_at_point φ.q e e' → D E φ.C.field f' = e' • ϑ

end geometric_setup_field_extension_valuation

namespace derivation_interpolation_data
open geometric_setup_field_extension_valuation

def regularity_condition : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (y : Φ.X), Φ.c y ≠ 0 ∧ (∀ᶠ z in nhds y, regular_and_invertible z (Φ.c y / Φ.c z)) ∧
  (∀ z, z ⤳ y → regular_and_invertible z (Φ.c y / Φ.c z)) ∧ ∀ f ∈ stalk_image_subring y, ∃ e ∈ stalk_image_subring y, Φ.power_condition (Φ.c y) f e

def open_set_characterization : Prop := ∀ Φ : geometric_setup_field_extension_valuation, IsOpen {z | Φ.slope_condition z} ∧ IsOpen {τ | Φ.fiber_slope_condition τ} ∧
  ∀ χ : Φ.reduction_problem_data, ∀ z ∈ χ.U, Φ.slope_condition z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a)

def extended_polynomial_valuation_conditions : Prop := ∀ Φ : geometric_setup_field_extension_valuation, ∃ (n : ℕ) (P : Fin n → Φ.finite_derivation_data), ⨆ j, (P j).U = ⊤

def universally_quantified_over_charts (P : ∀ {Φ : geometric_setup_field_extension_valuation} {E : Type} [Field E] [CharZero E], Φ.pullback_context E → Prop) : Prop :=
  ∀ (Φ : geometric_setup_field_extension_valuation) (E : Type) [Field E] [CharZero E] (φ : Φ.pullback_context E), P φ

def local_ring_hom_extension_property : Prop := universally_quantified_over_charts fun {Φ E} _ _ φ => ∀ P : Φ.affine_cover_pair, (derivative_region φ.q ∈ P.U → ∃ t ρ, φ.chart_satisfies_condition P t ρ) ∧
  ∀ t ρ, φ.chart_satisfies_condition P t ρ → is_denominator t ρ ∧ IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = degree_submodule (φ.i ⁻¹ᵁ P.U) ∧ ∀ (R : Type) [CommRing R] [Algebra E R]
      (ν : P.B →+* R), ν.comp (algebraMap _ _) = (algebraMap E R).comp t →
        ∃ μ : Algebra.adjoin E (Set.range ρ) →ₐ[E] R, ∀ a, μ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ = ν a

def smooth_point_condition : Prop := universally_quantified_over_charts fun {Φ _} _ _ φ => (∀ z, Φ.slope_condition (φ.i z)) ∧ Φ.fiber_slope_condition (derivative_region φ.t)

def discriminant_exists : Prop := universally_quantified_over_charts fun φ => ∃ ϑ, φ.period_matrix_structure ϑ

def wit_polynomial_condition : Prop := universally_quantified_over_charts fun {Φ E} _ _ φ => ∀ ϑ, φ.period_matrix_structure ϑ → ∀ z : φ.C.X, ∃ κ ≠ 0,
  stalk_eval_at_point φ.q (Φ.c (φ.i z) / Φ.c (derivative_region φ.q)) κ ∧ (∀ f ∈ stalk_image_subring z, ∃ e ∈ stalk_image_subring z, D E φ.C.field f = (e * κ) • ϑ) ∧
    ∃ f ∈ stalk_image_subring z, ∃ e, regular_and_invertible z e ∧ D E φ.C.field f = (e * κ) • ϑ

def number_field_specialization_property : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (E : Type) [Field E] [NumberField E] (φ : Φ.pullback_context E) (x : φ.C.pointed_stalk_hom),
  ∃ (τ κ : φ.C.field) (l : E), ideal_scaling_condition x τ ∧ l ≠ 0 ∧ φ.period_matrix_structure (κ • D E _ τ) ∧ ∀ T (m : ℕ) (η : Φ.K) η' α,
    (∀ z ∉ T, η / Φ.c (φ.i z) ^ m ∈ stalk_image_subring (φ.i z)) → stalk_eval_at_point φ.q (η / Φ.c (derivative_region φ.q) ^ m) η' →
    stalk_eval_at_point (x.1 ≫ φ.i) (η / Φ.c (derivative_region (x.1 ≫ φ.i)) ^ m) α → α ≠ 0 → periodic_function_structure x T m τ (η' * κ ^ m) (α * l ^ m)

def relative_dimension_one_smooth : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (V : Φ.T.Opens), (∀ τ ∈ V, Φ.fiber_slope_condition τ) →
  SmoothOfRelativeDimension 1 (Φ.π ∣_ V)

def tangent_lift_exists : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (E : Type) [Field E] (t : Spec (.of E) ⟶ Φ.T), Φ.fiber_slope_condition (derivative_region t) →
  ∃ φ : Φ.pullback_context E, φ.t = t

def transcendental_extension_isomorphism_scheme_function_field_main_construction : Prop := universally_quantified_over_charts fun {Φ E} _ _ φ => ∀ (P : Φ.affine_cover_pair) (L : Type) [Field L] [Algebra E L]
  (t : P.A →+* E) (ρ : P.B →+* L), (∀ g, stalk_value_at_closed_point φ.t (V := P.V) g (t g)) → is_denominator t ρ →
    Algebra.Transcendental E L → Nonempty (φ.C.field ≃ₐ[E] L)

def basic_open_specialization_property : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (P : Φ.affine_cover_pair) (g : P.A), finite_rational_points Φ.π →
  (∀ τ ∈ Φ.T.basicOpen (U := P.V) g, Φ.fiber_slope_condition τ) → is_special_submodule P.B g

def cone_ring_condition {X : Scheme.{0}} [IsIntegral X] (c : X → X.functionField) : Prop :=
  ∀ y, ∀ᶠ z in nhds y, regular_and_invertible z (c y / c z)

def property_implies_P (P : ∀ {X : Scheme.{0}} [IsIntegral X] {n n' : ℕ}, (X → X.functionField) →
    (Fin n → X.functionField) → (Fin n' → X.functionField) → ℕ → Prop) : Prop := ∀ (X : Scheme.{0}) [IsIntegral X]
  (n n' : ℕ) c (s : Fin n → X.functionField) (r : Fin n' → X.functionField) (k : ℕ), cone_ring_condition c →
    good_frame_structure_algebraic_number_theory_minkowski c s r k → P c s r k

def local_covering_regulation : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] [CompactSpace X] (π : X ⟶ T) (c : X → X.functionField)
  (O : X → X.Opens), cone_ring_condition c → has_pole_order_bound π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (W : Fin ν → X.Opens)
    (V : Fin ν → T.Opens) (η : Fin ν → X.functionField), ⨆ i, W i = ⊤ ∧ ∀ i, (∃ y, W i ≤ O y) ∧ W i ≤ π ⁻¹ᵁ V i ∧
      IsAffineOpen (V i) ∧ (∀ z, π z ∈ V i → η i / c z ^ m ∈ stalk_image_subring z) ∧ ∀ z ∈ W i, regular_and_invertible z (η i / c z ^ m)

def local_algebraic_regulation : Prop := property_implies_P fun {X} _ _ _ c s r k => ∀ y, ∃ (O : X.Opens) (j : _), y ∈ O ∧ r j ≠ 0 ∧
  ∀ z ∈ O, ∀ (m : ℕ) η i, regular_and_invertible z (η / c z ^ m) → s i ^ m / (r j ^ m * η ^ k) ∈ stalk_image_subring z

def global_algebraic_regulation : Prop := property_implies_P fun {X} _ _ _ c s r k => ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ X) a b
  (m : ℕ), nonvanishing_at_points p s a → nonvanishing_at_points p r b → ∃ l ≠ 0, ∀ η G α G' i j, s i ^ m = G * r j ^ m * η ^ k → stalk_eval_at_point p G G' →
    stalk_eval_at_point p (η / c (derivative_region p) ^ m) α → l * a i ^ m = G' * b j ^ m * α ^ k

def bounded_finiteness_condition : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (P : Φ.finite_derivation_data) (n m : ℕ) (N : ℕ+), finite_rational_points Φ.π → ∃ (M c : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.pullback_context E) (τ κ : φ.C.field) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E), φ.period_matrix_structure (κ • D E _ τ) → quadratic_extension_data n z G → ∃ Z : Finset (φ.C.field × φ.C.field × E),
      Z.card ≤ M ∧ (∀ z ∈ Z, schwarz_condition τ M (c * (sum_log_height_coefficients G + finrank ℚ E)) z) ∧ ∀ (β : ℕ+ → Set φ.C.field)
        (η : Φ.K) η',
        norm_structure_extended_scheme_height_properties β → frame_condition_D φ.q (β N) P.U (insert (η / P.e ^ m) P.section_space_on_open) →
          stalk_eval_at_point φ.q (η / Φ.c (derivative_region φ.q) ^ m) η' → ∃ z ∈ Z, tendsto_cubic_bound (β (N * N')) m (η' * κ ^ m) z

def uniform_regulation_bound : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n : ℕ),
  has_pole_order_bound Φ.π Φ.c → finite_rational_points Φ.π → good_frame_structure_algebraic_number_theory_minkowski Φ.c s r k → ∃ m > 0, ∃ (M c : ℕ) (N : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.pullback_context E) (x : φ.C.pointed_stalk_hom) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E) a b, quadratic_extension_data n z G → nonvanishing_at_points (x.1 ≫ φ.i) s a → nonvanishing_at_points (x.1 ≫ φ.i) r b →
      auxiliary_specialization_data_existence x a b m k M N (c * (sum_log_height_coefficients G + finrank ℚ E))

end derivation_interpolation_data
end bounded_height_framework.smooth_proper_integral_curve
