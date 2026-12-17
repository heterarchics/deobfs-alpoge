import Proofs.derivation_presentation_structure
import Proofs.geometric_height_conjecture

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
open derivation_interpolation_data geometric_setup_field_extension_valuation MeasureTheory

section
variable {X : Scheme.{0}} [IsIntegral X] {K L : Type} [Field K] [Field L] [Algebra K L]

def specialization_set (q : Spec (.of L) ⟶ X) : Set L := {w | ∃ f, stalk_eval_at_point q f w}

def ultrafilter_limit_point (𝒰 : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] (ℓ : (∀ k, E k) →+* L)
    (p : ∀ k, Spec (.of (E k)) ⟶ X) (q : Spec (.of L) ⟶ X) : Prop :=
  (∀ U : X.Opens, derivative_region q ∈ U ↔ ∀ᶠ k in 𝒰, derivative_region (p k) ∈ U) ∧ ∀ f w, stalk_eval_at_point q f (ℓ w) ↔ ∀ᶠ k in 𝒰, stalk_eval_at_point (p k) f (w k)

def zero_preserving_map (q : Spec (.of L) ⟶ X) (W : ValuationSubring L) (p : Spec (.of K) ⟶ X) : Prop :=
  Over K W ∧ ∀ f a, stalk_eval_at_point p f a → ∃ w, stalk_eval_at_point q f w ∧ W.valuation (w - algebraMap K L a) < 1

def lifting_property_submodule_rank_annihilator (Φ : geometric_setup_field_extension_valuation) (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X) : Prop :=
  q ≫ Φ.π = spec (algebraMap K L) ≫ t ∧ adjoin K (specialization_set q) = ⊤ ∧ Algebra.Transcendental K L ∧ Φ.fiber_slope_condition (derivative_region t)

structure tower_structure (Φ : geometric_setup_structure) {n : ℕ} (q : Spec (.of L) ⟶ Φ.X) (W : Fin (n + 1) → ValuationSubring L)
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) : Prop where
  lifted_polynomial : lifting_property_submodule_rank_annihilator Φ.togeometric_setup_field_extension_valuation (p 0 ≫ Φ.π) q
  base : ∀ j, p j ≫ Φ.π = p 0 ≫ Φ.π
  injective : Function.Injective p
  evaluation_ratio_identity : ∀ j, zero_preserving_map q (W j) (p j)
  mem : ∀ j : Fin n, derivative_region (p j.succ) ∈ Set.range Φ.z

def transcendence_with_valuation {n : ℕ} (W : Fin n → ValuationSubring L) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K)
    (a : Fin n → K) : Prop :=
  quadratic_extension_data N z G ∧ Transcendental K (z 0) ∧ ∀ j, z 0 ∉ W j ∨ (W j).valuation (z 0 - algebraMap K L (a j)) < 1

def membership_alternative (b : Set L) (m : ℕ) (s : L) (z : L × L × K) : Prop :=
  tendsto_cubic_bound b m s z ∨ z.1 ∈ b ∧ s * (z.1 / z.2.1) ^ m ∈ b ∧ s * (z.1 / z.2.1) ^ m / z.1 ∈ b

end

def universal_property_scheme_modular_axioms_implications (P : ∀ (Φ : geometric_setup_field_extension_valuation) (_ : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] {K : Type} [Field K],
    ((∀ k, E k) →+* K) → (∀ k, Spec (.of (E k)) ⟶ Φ.X) → Prop) : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (𝒰 : Ultrafilter ℕ)
  (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K] (e : (∀ k, E k) →+* K) p, ultraproduct_ring_homomorphism 𝒰 e → P Φ 𝒰 e p

def existence_of_limit : Prop := universal_property_scheme_modular_axioms_implications fun _ 𝒰 _ _ _ _ e p => ∃ q, ultrafilter_limit_point 𝒰 e p q

def uniqueness_of_limit : Prop := universal_property_scheme_modular_axioms_implications fun _ 𝒰 _ _ _ _ e p => ∀ p' q, ultrafilter_limit_point 𝒰 e p q → ultrafilter_limit_point 𝒰 e p' q →
  ∀ᶠ k in 𝒰, p k = p' k

def compatibility_of_limits : Prop := universal_property_scheme_modular_axioms_implications fun Φ 𝒰 {E} _ {K} _ e p => ∀ (L : ℕ → Type) [∀ k, Field (L k)] (Ω : Type) [Field Ω]
  (ℓ : (∀ k, L k) →+* Ω) (σ : ∀ k, E k →+* L k) (ψ : K →+* Ω) q p' q', ultraproduct_ring_homomorphism 𝒰 ℓ →
  (∀ w, ψ (e w) = ℓ fun k => σ k (w k)) → (∀ k, q k ≫ Φ.π = spec (σ k) ≫ p k ≫ Φ.π) → ultrafilter_limit_point 𝒰 e p p' →
    ultrafilter_limit_point 𝒰 ℓ q q' → q' ≫ Φ.π = spec ψ ≫ p' ≫ Φ.π

def epi_spec_lifting_property : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] (ψ : L →+* Ω), Epi (spec ψ) ∧ ∀ (X : Scheme.{0}) [IsIntegral X]
  (q : Spec (.of Ω) ⟶ X), specialization_set q ⊆ Set.range ψ → ∃ q₀, spec ψ ≫ q₀ = q

def specialization_factorization : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (P : Φ.affine_cover_pair) (K L : Type) [Field K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), q ≫ Φ.π = spec (algebraMap K L) ≫ t → derivative_region q ∈ P.U →
    ∃ (t' : P.A →+* K) (ρ : P.B →+* L), (∀ g, stalk_value_at_closed_point t (V := P.V) g (t' g)) ∧ (∀ a, stalk_eval_at_point q (P.ι a) (ρ a)) ∧
      ρ.comp (algebraMap _ _) = (algebraMap K L).comp t' ∧ adjoin K (Set.range ρ) = adjoin K (specialization_set q)

def ultrafilter_limit_transfer : Prop := ∀ (Φ : geometric_setup_structure) (χ : Φ.reduction_problem_data) (u : χ.B) (n N : ℕ) (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type)
  [∀ k, Field (E k)] [∀ k, CharZero (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K) (q : ∀ k, Spec (.of (L k)) ⟶ Φ.X) (W : ∀ k, Fin (n + 1) → ValuationSubring (L k))
  (p : ∀ k, Fin (n + 1) → (Spec (.of (E k)) ⟶ Φ.X)) (z : ∀ k, Fin 2 → L k) (G : ∀ k, MvPolynomial (Fin 2) (E k))
  (a : ∀ k, Fin (n + 1) → E k), ultraproduct_ring_homomorphism 𝒰 e → (∀ k, tower_structure Φ (q k) (W k) (p k) ∧
    transcendence_with_valuation (W k) N (z k) (G k) (a k) ∧ derivative_region (q k) ∈ Φ.X.basicOpen (U := χ.U) (χ.δ u)) →
      ∃ (L' : Type) (_ : Field L') (_ : Algebra K L') (q' : Spec (.of L') ⟶ Φ.X) (W' : _)
        (p' : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) (z' : _) (G' : MvPolynomial (Fin 2) K), tower_structure Φ q' W' p' ∧
        transcendence_with_valuation W' N z' G' (fun j => e fun k => a k j) ∧ (∀ m, G'.coeff m = e fun k => (G k).coeff m) ∧
          ultrafilter_limit_point 𝒰 e (fun k => p k 0) (p' 0)

def induction_on_valuation_data (P : ∀ (Φ : geometric_setup_structure) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L],
    (Spec (.of L) ⟶ Φ.X) → (Fin (n + 1) → ValuationSubring L) → (Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) → Prop) : Prop :=
  ∀ (Φ : geometric_setup_structure) (n : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)), tower_structure Φ q W p → P Φ q W p

def base_change_invariance : Prop := induction_on_valuation_data fun Φ _ {K L} _ _ _ q W p => ∀ (K' L' : Type) [Field K'] [Field L'] [Algebra K' L']
  (σ : K →+* K') (ψ : L →+* L') (W' : _ → ValuationSubring L'), ψ.comp (algebraMap K L) = (algebraMap K' L').comp σ →
  adjoin K' (Set.range ψ) = ⊤ → Algebra.Transcendental K' L' → (∀ j, Over K' (W' j) ∧ (W' j).comap ψ = W j) →
    tower_structure Φ (spec ψ ≫ q) W' fun j => spec σ ≫ p j

def point_classification : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), lifting_property_submodule_rank_annihilator Φ t q →
    ∃ (φ : Φ.pullback_context K) (e : φ.C.field ≃ₐ[K] L), φ.t = t ∧ q = spec (e : φ.C.field →+* L) ≫ φ.q

def chart_completeness : Prop := universally_quantified_over_charts fun {Φ E} _ _ φ => lifting_property_submodule_rank_annihilator Φ φ.t φ.q ∧
  (Function.Injective fun x : φ.C.pointed_stalk_hom => x.1 ≫ φ.i) ∧ (∀ p : Spec (.of E) ⟶ Φ.X, p ≫ Φ.π = φ.t ↔ ∃ x : φ.C.pointed_stalk_hom,
    x.1 ≫ φ.i = p) ∧ ∀ (x : φ.C.pointed_stalk_hom) W, zero_preserving_map φ.q W (x.1 ≫ φ.i) ↔ W.toSubring = stalk_image_subring x.sequence_term

def permutation_agreement_data : Prop := ∀ (F : Type) [Field F] (C C' : smooth_proper_integral_curve F) (e : C'.field ≃ₐ[F] C.field), ∃ f : C.X ≅ C'.X,
  f.hom ≫ C'.hom = C.hom ∧ ∀ (x : C.pointed_stalk_hom) (x' : C'.pointed_stalk_hom),
    (∀ g, e g ∈ stalk_image_subring x.sequence_term ↔ g ∈ stalk_image_subring x'.sequence_term) → x.1 ≫ f.hom = x'.1

def finite_specialization_set : Prop := induction_on_valuation_data fun Φ {n K _} _ _ _ _ W _ => Φ.finite_rational_points n →
  {x : Spec (.of K) ⟶ Φ.X | ∃ q p, tower_structure Φ q W p ∧ p 0 = x}.Finite

def automorphism_infinite_orbit : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : Subfield K) (α : K),
  Transcendental k α → ∃ σ : ℕ → K ≃+* K, (Function.Injective fun i => σ i α) ∧ ∀ i, ∀ a ∈ k, σ i a = a

def automorphism_extension_to_algebra : Prop := ∀ (K L : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field L] [Algebra K L]
  (k : Subfield K) (α : K) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K), Transcendental k α → quadratic_extension_data N z G →
  Transcendental K (z 0) → (∀ m, G.coeff m ∈ k) → ∃ (σ : ℕ → K ≃+* K) (ψ : ℕ → L ≃+* L),
    (Function.Injective fun i => σ i α) ∧ ∀ i, (∀ a ∈ k, σ i a = a) ∧ ψ i (z 0) = z 0 ∧
      ∀ a, ψ i (algebraMap K L a) = algebraMap K L (σ i a)

def algebraic_over_subfield (Φ : geometric_setup_structure) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : Fin (n + 1) → ValuationSubring L) (x : Spec (.of K) ⟶ Φ.X) : Prop := Φ.finite_rational_points n → ∀ (k : Subfield K) N z
  (G : MvPolynomial (Fin 2) K) a, transcendence_with_valuation W N z G a → (∀ m, G.coeff m ∈ k) → (∀ j, a j ∈ k) →
    ∀ α ∈ specialization_set x, IsAlgebraic k α

def algebraically_closed_algebraicity : Prop := induction_on_valuation_data fun Φ _ {K _} _ _ _ _ W p => IsAlgClosed K → algebraic_over_subfield Φ W (p 0)

def unconditional_algebraicity : Prop := induction_on_valuation_data fun Φ _ _ _ _ _ _ _ W p => algebraic_over_subfield Φ W (p 0)

def height_bound_on_open (Φ : geometric_setup_structure) (U : Φ.X.Opens) : Prop := ∀ (n N : ℕ) (f : Φ.K), Φ.finite_rational_points n → ∃ c : ℕ,
  ∀ (E L : Type) [Field E] [NumberField E] [Field L] [Algebra E L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of E) ⟶ Φ.X)) z (G : MvPolynomial (Fin 2) E) a α, tower_structure Φ q W p →
    transcendence_with_valuation W N z G a → derivative_region q ∈ U → stalk_eval_at_point (p 0) f α →
      logHeight₁ α ≤ c * (sum_log_height_coefficients G + ∑ j, logHeight₁ (a j) + finrank ℚ E)

def height_bound_on_chart_opens : Prop := ∀ (Φ : geometric_setup_structure) (χ : Φ.reduction_problem_data) (u : χ.B), height_bound_on_open Φ (Φ.X.basicOpen (U := χ.U) (χ.δ u))

def all_heights_bounded_above : Prop := ∀ Φ : geometric_setup_structure, height_bound_on_open Φ ⊤

def uniform_polynomial_property_scheme (Φ : geometric_setup_structure) (n N : ℕ) (P : ∀ {E : Type} [Field E] [NumberField E] (φ : Φ.pullback_context E), φ.C.pointed_stalk_hom → ℝ →
    Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.pullback_context E) (x : φ.C.pointed_stalk_hom) (y : Fin n → φ.C.pointed_stalk_hom) H,
  Function.Injective y → φ.i x.sequence_term ∉ Set.range Φ.z → (∀ j, φ.i (y j).sequence_term ∈ Set.range Φ.z) → 0 ≤ H →
    transcendence_approximation_property (insert x (Set.range y)) N H → P φ x H

def main_uniform_bound_conjecture : Prop := ∀ (Φ : geometric_setup_structure) (n N : ℕ) (f : Φ.K), Φ.finite_rational_points n → ∃ c : ℕ,
  uniform_polynomial_property_scheme Φ n N fun {E} _ _ φ x H => ∀ α, stalk_eval_at_point (x.1 ≫ φ.i) f α → logHeight₁ α ≤ c * (H + finrank ℚ E)

def formally_unramified_nonvanishing : Prop := universally_quantified_derivation_property fun {A B} _ _ _ δ => derivation_is_jacobian δ → ∀ (p : Ideal B) [p.IsPrime], ∀ a ∈ p,
  Algebra.FormallyUnramified A (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a}) → δ a ∉ p

def function_range_characterization : Prop := ∀ Φ : geometric_setup_structure, cone_ring_condition Φ.f ∧ cone_ring_condition Φ.log_of_bounded ∧
  ∀ y, Φ.f y ∈ stalk_image_subring y ∧ (regular_and_invertible y (Φ.f y) ↔ y ∉ Set.range Φ.z)

def division_vanishing_transfer : Prop := ∀ (Φ : geometric_setup_structure) (χ : Φ.reduction_problem_data) (a : χ.B), ∀ y ∈ χ.U, y ∈ Set.range Φ.z →
  regular_and_invertible y (χ.ι a / Φ.f y) → regular_and_invertible y (χ.ι (χ.δ a))

def submodule_filtration_floor_decomposition : Prop := ∀ Φ : geometric_setup_structure, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.finite_derivation_data) (a : ∀ j, (P j).B),
  ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ U j ≤ (P j).U ∧ (∀ z ∈ U j, regular_and_invertible z ((P j).ι (a j) / Φ.f z)) ∧
    ((∀ z ∈ U j, regular_and_invertible z ((P j).ι (a j))) ∨ ∀ z ∈ U j, regular_and_invertible z ((P j).ι ((P j).δ (a j))))

def compact_power_regularity : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (c f : X → X.functionField) s g,
  IsCompact (U : Set X) → cone_ring_condition c → cone_ring_condition f →
  (∀ z ∈ U, s / c z ∈ stalk_image_subring z ∧ (regular_and_invertible z (s / c z) → g / f z ∈ stalk_image_subring z)) →
    ∃ N > 0, ∀ z ∈ U, (s / c z) ^ N * (g / f z) ∈ stalk_image_subring z

def fiber_product_cover_bound : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (c f : Φ.X → Φ.K) (O : Φ.X → Φ.X.Opens), cone_ring_condition c → cone_ring_condition f →
  integral_closeness_condition Φ.π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (y : Fin ν → Φ.X) (W : Fin ν → Φ.X.Opens) (V : Fin ν → Φ.T.Opens)
    (η : Fin ν → Φ.K), ⨆ i, W i = ⊤ ∧ ∀ i, W i ≤ O (y i) ∧ W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧
      (∀ z ∈ W i, regular_and_invertible z (η i / c z ^ m) ∧ regular_and_invertible z (f (y i) / f z)) ∧
        ∀ z, Φ.π z ∈ V i → η i / c z ^ m ∈ stalk_image_subring z ∧ η i / c z ^ m * (f (y i) / f z) ∈ stalk_image_subring z

def transcendental_height_bound : Prop := ∀ (m M N : ℕ) (δ : ℝ), 0 < m → 0 < δ → ∃ c ≥ (1 : ℝ), holds_for_all_number_field_extensions_field_extension_valuation fun F K _ _ _ _ =>
  ∀ (σ : F →+* ℂ) (τ s : K) (H : ℝ) (Z : Finset (K × K × F)), Transcendental F τ → Z.card ≤ M →
    (∀ z ∈ Z, schwarz_condition τ M H z) → (∀ χ : padic_norm_bounds K σ, ∃ z ∈ Z, membership_alternative {x | ‖χ.1 x‖ ≤ N} m s z) →
      lindelof_integral σ m s τ ≤ ENNReal.ofReal (c * ∏ z ∈ Z, (max 1 ‖σ z.2.2‖⁻¹) ^ δ)

def place_log_inequality : Prop := ∀ (E : Type) [Field E] [NumberField E] (R : Finset E) (α e : InfinitePlace E → E)
  (α' e' : FinitePlace E → E), 0 ∉ R → (∀ v, α v ≠ 0 ∧ e v ∈ R) → (∀ v, α' v ≠ 0 ∧ e' v ∈ R) → (Set.range α').Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v / e v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v / e' v)) ≤
      ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) +
        ∑ x ∈ R, logHeight₁ x

def auxiliary_diophantine_condition {E : Type} [Field E] [NumberField E] {C : smooth_proper_integral_curve E} (x : C.pointed_stalk_hom) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field × E)) (R : Finset E), ideal_scaling_condition x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, periodic_function_structure x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, schwarz_condition τ M H z) ∧ 0 ∉ R ∧ ∑ e ∈ R, logHeight₁ e ≤ H ∧
    ∀ β : ℕ+ → Set E, norm_structure_extended_scheme_height_properties β → ∃ y ∈ Y, (∃ e ∈ R, ∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * (y.2 / e) ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, norm_structure_extended_scheme_height_properties β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, membership_alternative (β' N) m y.1 z

def height_ratio_bound_modular_axioms_implications : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : smooth_proper_integral_curve E) (x : C.pointed_stalk_hom) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 →
  auxiliary_diophantine_condition x T a b m k M N H → height_bound_inequality_field_extension_valuation x T m h →
    m * (logHeight a - logHeight b) ≤ k * h + (k + 1) * H + c * finrank ℚ E

def section_height_finiteness (Φ : geometric_setup_field_extension_valuation) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) {V : Φ.T.Opens} (g : Set Γ(Φ.T, V)) (m : ℕ) :
    Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.pullback_context E) (τ κ : φ.C.field) (H : ℝ), 0 ≤ H →
    φ.period_matrix_structure (κ • D E _ τ) → (∀ a ∈ g, ∀ γ, stalk_value_at_closed_point φ.t a γ → logHeight₁ γ ≤ H) →
      ∃ Z : Finset (φ.C.field × φ.C.field × E), Z.card ≤ M ∧ (∀ z ∈ Z, schwarz_condition τ M H z) ∧ ∀ β (η : Φ.K) η', norm_structure_extended_scheme_height_properties β →
        frame_condition_D φ.q (β N) U (S η) → stalk_eval_at_point φ.q (η / Φ.c (derivative_region φ.q) ^ m) η' →
          ∃ z ∈ Z, membership_alternative (β (N * N')) m (η' * κ ^ m) z

def local_section_height_bound : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (P : Φ.finite_derivation_data) (U : Φ.X.Opens) (m : ℕ), U ≤ P.U →
  section_height_finiteness Φ U (fun η => insert (η / P.e ^ m) P.section_space_on_open) (V := P.V) P.g m

def vanishing_section_height_bound : Prop := ∀ (Φ : geometric_setup_field_extension_valuation) (P : Φ.finite_derivation_data) (U : Φ.X.Opens) (a : P.B) (m : ℕ), 0 < m → U ≤ P.U →
  (∀ z ∈ U, regular_and_invertible z (P.ι (P.δ a))) →
    section_height_finiteness Φ U (fun η => {P.ι a, η * P.ι a ^ (m - 1) / (P.e * P.ι (P.δ a)) ^ m}) (V := P.V) P.g m

def existence_of_affine_cover_with_approximation : Prop := ∀ Φ : geometric_setup_structure, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.finite_derivation_data), ⨆ j, U j = ⊤ ∧
  ∀ j, IsAffineOpen (U j) ∧ ∀ m > 0, ∃ S, section_height_finiteness Φ.togeometric_setup_field_extension_valuation (U j) S (V := (P j).V) (P j).g m ∧
    ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / (Φ.log_of_bounded z ^ m * Φ.f z) ∈ stalk_image_subring z → S η ⊆ stalk_image_subring z

def bounded_approximation_existence_modular_axioms_implications : Prop := ∀ (Φ : geometric_setup_structure) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n N₀ : ℕ),
  integral_closeness_condition Φ.π Φ.log_of_bounded → Φ.finite_rational_points n → good_frame_structure_algebraic_number_theory_minkowski Φ.log_of_bounded s r k → ∃ c : ℕ, ∀ m₀, ∃ m > m₀, ∃ (M : ℕ) (N : ℕ+),
    uniform_polynomial_property_scheme Φ n N₀ fun {E} _ _ φ x H => ∀ a b, nonvanishing_at_points (x.1 ≫ φ.i) s a → nonvanishing_at_points (x.1 ≫ φ.i) r b →
      auxiliary_diophantine_condition x (φ.i ⁻¹' Set.range Φ.z) a b m k M N (c * (H + finrank ℚ E))

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
