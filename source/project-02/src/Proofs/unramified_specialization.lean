import Proofs.field_valuation_structure
import Proofs.integral_element_valuation

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial IsLocalRing
open bounded_height_framework.height_bound_conjectures_2.Field (field_membership_via_valuation_subring holds_for_all_nontrivial_derivations)
open scoped LaurentSeries

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def has_formally_unramified_quotient_modulo_ideal (B : Subalgebra R K) (T : Set (ValuationSubring K)) : Prop := ∃ J : Ideal B,
  (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) ∧ Module.Finite R (B ⧸ J) ∧ Algebra.FormallyUnramified R (B ⧸ J)

def admissible_growth (𝒜 : Set (Subalgebra R K × K)) (T : Set (ValuationSubring K)) : Prop := ∀ c ∈ 𝒜, ∃ J : Ideal c.1,
  (∀ f ∈ J, ∀ P ∈ T, (c.1 : Set K) ⊆ P → P.valuation f.1 < 1) ∧ Algebra.FormallyUnramified R (c.1 ⧸ J)

variable (R) in
def valuation_subring_over_local_ring [IsLocalRing R] (W : ValuationSubring K) : Prop :=
  Over R W ∧ ∀ a ∈ maximalIdeal R, W.valuation (algebraMap R K a) < 1

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def pairwise_condition_abbreviation (g : ℕ) (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (φ : V) : Prop := ∃ (κ L : Type) (_ : Field κ)
  (_ : Field L) (_ : Algebra κ L) (ρ : V →+* L), (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ transcendental_growth_condition κ L g ∧
    ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def specialization_with_negative_order (g : ℕ) (w : AbsoluteValue k ℝ) (j : K →ₐ[k] k⸨X⸩) {V : ValuationSubring K} (φ : V) : Prop :=
  pairwise_condition_abbreviation g w φ ∧ field_membership_via_valuation_subring j φ.1 ∧ (j φ.1).order < 0

def exists_specialization_with_unramified_quotient (g : ℕ) (w : AbsoluteValue k ℝ) (O : ValuationSubring k) (j : K →ₐ[k] k⸨X⸩)
    (T : Set (ValuationSubring K)) : Prop := ∃ (V : ValuationSubring K) (φ : V), specialization_with_negative_order g w j φ ∧ has_formally_unramified_quotient_modulo_ideal (convex_closure O φ.1) T

end

def existence_valuation_subring_bundle {X : Scheme.{0}} [IsIntegral X] (T : Set X) : Set (ValuationSubring X.functionField) :=
  {W | ∃ y ∈ T, W.toSubring = stalk_image_subring y}

def dedekind_derivation_predicate_schema (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ℕ) (_ : FinitePlace F)
    (_ : ValuationSubring F) (_ : K →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (g : ℕ) (w : FinitePlace F) (O : ValuationSubring F) (j : K →ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) →
    transcendental_growth_condition F K g → (∃ t, (j t).order = 1) → P g w O j

structure valuation_subring_data_structure {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : pullback_context M) (P₀ : ValuationSubring M.K) (T : Set (ValuationSubring M.K))
    (B : Subalgebra M.O M.K) : Prop where
  finite : T.Finite
  off : P₀ ∉ T
  place : ∀ P ∈ insert P₀ T, Over M.F P ∧ P ≠ ⊤
  chain_from_atTop_convergence : admissible_growth M.torsor_construction (insert P₀ T)
  mem : ∀ f, f ∈ B ↔ f ∈ Γ.V ∧ ∀ P ≠ P₀, Over M.F P → f ∈ P
  lifted_polynomial : dedekind_fraction_ring_structure (Algebra.adjoin M.F (B : Set M.K))
  fibre : ∃ B' : Subalgebra M.residue_field_of_lift Γ.L, (B' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ B} ∧ dedekind_fraction_ring_structure B'

def transcendental_degree_condition : Prop := holds_for_all_nontrivial_derivations fun {k K} _ _ _ _ j => ∀ (y : K) (n : ℕ), field_membership_via_valuation_subring j y → (j y).order = -(n : ℤ) →
  0 < n → Transcendental k y ∧ finrank k⟮y⟯ K = n ∧ ∀ f, f ∈ convex_closure k y ↔ field_membership_via_valuation_subring j f

def perfect_field_valuation_transfer : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ u : K, Transcendental k u → k⟮u⟯ = ⊤ → transcendental_growth_condition k K 0 ∧ convex_closure k u = Algebra.adjoin k {u}) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, transcendental_growth_condition k K 0 → (∃ t, (j t).order = 1) → (∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0) ∧
      ∀ u : K, k⟮u⟯ = ⊤ → (j u).order < 0 → field_membership_via_valuation_subring j u ∧ (j u).order = -1

def structure_equivalence_section_bundle_quotient : Prop := dedekind_derivation_predicate_schema fun {F K} _ _ _ _ g w _ j => ∀ (V : ValuationSubring K) (φ : V), pairwise_condition_abbreviation g w.1 φ →
  ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), integral_covering_and_lifting.graded_automorphism μ Φ ∧
    (∀ f, field_membership_via_valuation_subring j f → (f ∈ V ↔ ∀ n, w ((Φ (j f)).coeff n) ≤ 1)) ∧ ∀ n : ℕ, 2 * g ≤ n → ∃ f : V, field_membership_via_valuation_subring j f.1 ∧
      (Φ (j f.1)).order = -(n : ℤ) ∧ (Φ (j f.1)).leadingCoeff = 1 ∧ (0 < n → specialization_with_negative_order g w.1 j f)

def smooth_integral_closure_property : Prop := dedekind_derivation_predicate_schema fun {_ K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V), pairwise_condition_abbreviation g w.1 φ →
  ∀ ψ ∈ ({φ.1, φ.1⁻¹} : Set K), Algebra.Smooth O (convex_closure O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

def valuation_ring_adjoin_property_field_extension_valuation_2 : Prop := dedekind_derivation_predicate_schema fun {F K} _ _ _ _ g w O j => ∀ (V : ValuationSubring K) (φ : V), specialization_with_negative_order g w.1 j φ →
  (∀ f, f ∈ convex_closure O φ.1 ↔ field_membership_via_valuation_subring j f ∧ f ∈ V) ∧ Algebra.adjoin F (convex_closure O φ.1 : Set K) = convex_closure F φ.1 ∧
    (∀ f ∈ convex_closure F φ.1, ∃ a : O, a ≠ 0 ∧ a • f ∈ convex_closure O φ.1) ∧
      ∃ s : convex_closure O φ.1⁻¹ →ₐ[O] O, ∀ b, 0 ≤ (j b.1).order ∧ (s b : F) = (j b.1).coeff 0

def residue_field_valuation_preservation : Prop := dedekind_derivation_predicate_schema fun {F K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V) (κ L : Type)
  [Field κ] [Field L] [Algebra κ L] (ρ : V →+* L), pairwise_condition_abbreviation g w.1 φ → Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range →
    Transcendental κ (ρ φ) ∧ ρ '' {f | f.1 ∈ convex_closure O φ.1} = convex_closure κ (ρ φ)

def existence_of_approximation_data_field_extension_valuation : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) (W : ValuationSubring M.K), valuation_subring_over_local_ring M.O W →
  ∃ Q A, good_chart_condition Γ Q A ∧ valuation_dominance_condition_main_multivariable_approximation W (A : Set M.K)

def unique_approximation_property_field_extension_valuation : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) Q A (T : Set (ValuationSubring M.K)), good_chart_condition Γ Q A →
  admissible_growth M.torsor_construction T → (∀ P ∈ T, Over M.F P ∧ P ≠ ⊤) → ∀ P ∈ T, (A : Set M.K) ⊆ P →
    (∀ P' ∈ T, (A : Set M.K) ⊆ P' → P' = P) ∧ ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) < 1 →
      ∃ c ∈ maximalIdeal M.O, ∃ a ∈ A, P.valuation (f.1 - c • a) < 1

def valuation_subring_approximation_condition : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) P₀ T B, valuation_subring_data_structure Γ P₀ T B → ∀ P ∈ T, ∀ W ≤ P, valuation_subring_over_local_ring M.O W →
  (∀ y, W.valuation y < 1 → ∃ c ∈ maximalIdeal M.O, ∃ y' ∈ W, y = c • y') ∧ ∀ Q A, good_chart_condition Γ Q A →
    valuation_dominance_condition_main_multivariable_approximation W (A : Set M.K) → B ≤ A ∧ ∀ y, y ∈ W ↔ ∃ a ∈ A, P.valuation (y - a) < 1

def approximation_by_subalgebra_element_field_extension_valuation : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) P₀ T B, valuation_subring_data_structure Γ P₀ T B → ∀ y,
  (∀ P ∈ T, ∀ W ≤ P, valuation_subring_over_local_ring M.O W → y ∈ W) → ∃ b ∈ B, ∀ P ∈ T, ∀ W ≤ P, valuation_subring_over_local_ring M.O W → W.valuation (y - b) < 1

def formally_unramified_criterion : Prop := dvr_predicate_wrapper fun O F _ _ _ _ => PerfectField F → PerfectField (ResidueField O) → ∀ (E : Type)
  [CommRing E] [IsReduced E] [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  (C : Subalgebra O E) (π : O), Irreducible π → C ≤ integralClosure O E →
  (∀ e ∈ integralClosure O E, ∃ c ∈ C, ∃ e' ∈ integralClosure O E, e = c + π • e') →
  (∀ e ∈ integralClosure O E, ∀ e' ∈ integralClosure O E, e ^ 2 = π • e' → ∃ e'' ∈ integralClosure O E, e = π • e'') →
    Module.Finite O C ∧ Algebra.FormallyUnramified O C

def valuation_data_implies_property : Prop := ∀ (M : auxiliary_polynomial_system_height_bound_transcendence) (Γ : pullback_context M) P₀ T B, valuation_subring_data_structure Γ P₀ T B → has_formally_unramified_quotient_modulo_ideal B T

def valuation_transfer_with_adjoin : Prop := dedekind_derivation_predicate_schema fun {F K} _ _ _ _ g w O j => ∀ (𝒜 : Set (Subalgebra O K × K))
  (P₀ : ValuationSubring K) (T : Set (ValuationSubring K)), atlas_condition 𝒜 → (∀ f, 0 ≤ (j f).order ↔ f ∈ P₀) → T.Finite →
  P₀ ∉ T → (∀ P ∈ T, Over F P ∧ P ≠ ⊤) → admissible_growth 𝒜 (insert P₀ T) → exists_specialization_with_unramified_quotient g w.1 O j T

def ideal_valuation_correspondence : Prop := dedekind_derivation_predicate_schema fun {_ K} _ _ _ _ g w O j => ∀ (T : Set (ValuationSubring K))
  (I : Ideal (valuation_adjoin_subalgebra j)), (∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    exists_specialization_with_unramified_quotient g w.1 O j T → smooth_formally_unramified_subalgebra g I w.1

def valuation_subring_existence_from_smooth : Prop := dedekind_derivation_predicate_schema fun {F K} _ _ _ _ g w O j => 0 < g → ∀ (ι : valuation_adjoin_subalgebra j →ₐ[F] F⸨X⸩) (μ : F)
  (B : Subalgebra O.toSubring (valuation_adjoin_subalgebra j)), local_chart_compatibility g w.1 ι μ → (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) →
  Submodule.span F (B : Set (valuation_adjoin_subalgebra j)) = ⊤ → Algebra.Smooth O.toSubring B → ∃ (V : ValuationSubring K) (φ : V),
    specialization_with_negative_order g w.1 j φ ∧ ∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 → (a ∈ B ↔ f ∈ V)

def valuation_subring_integral_criterion : Prop := dedekind_derivation_predicate_schema fun {_ K} _ _ _ _ g w O j => 0 < g → ∀ (T : Set (ValuationSubring K))
  (I : Ideal (valuation_adjoin_subalgebra j)), (∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    smooth_formally_unramified_subalgebra g I w.1 → exists_specialization_with_unramified_quotient g w.1 O j T

def formally_unramified_iff_discriminant_unit : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : O[X]), g.Monic →
  (Algebra.FormallyUnramified O (AdjoinRoot g) ↔ IsUnit g.discr)

def valuation_subring_adjoin_correspondence : Prop := dedekind_derivation_predicate_schema fun {F K} _ _ _ _ g w O j => g = 0 → (∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 →
  ∃ (V : ValuationSubring K) (φ : V), φ.1 = y ∧ specialization_with_negative_order g w.1 j φ ∧ convex_closure O y = Algebra.adjoin O {y}) ∧
    ∀ (V : ValuationSubring K) (φ : V), specialization_with_negative_order g w.1 j φ →
      ∃ y : K, F⟮y⟯ = ⊤ ∧ (j y).order < 0 ∧ convex_closure O φ.1 = Algebra.adjoin O {y}

def monic_divisibility_valuation_equivalence : Prop := dedekind_derivation_predicate_schema fun {F K} _ _ _ _ g w O j => g = 0 → ∀ (T : Set (ValuationSubring K)) (u : K)
  (f : F[X]), F⟮u⟯ = ⊤ → (j u).order < 0 → f.Monic → (∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) →
    (exists_specialization_with_unramified_quotient g w.1 O j T ↔ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w)

def vanishing_at_points : Prop := ∀ (F : Type) [Field F] (C : smooth_proper_integral_curve F) (y : C.X) (W : ValuationSubring C.field),
  W.toSubring = stalk_image_subring y → (∀ f, integral_element_at_point y f ↔ W.valuation f < 1) ∧ (IsClosed {y} ↔ W ≠ ⊤) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (ρ : W →+* Ω), Function.Surjective ρ →
      (∀ (a : F) (f : W), f.1 = algebraMap F _ a → ρ f = algebraMap F Ω a) → C.hom.residueDegree y = finrank F Ω

def integral_model_function_field_iso : Prop := dvr_smooth_pullback_predicate fun {F} _ C O 𝒳 t i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  (∀ a : O, e (section_ring_hom t a) = algebraMap F C.field a) ∧ ∀ y, e '' stalk_image_subring (i y) = stalk_image_subring y

def smooth_proper_etale_subalgebra_existence : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X Z : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
  (e : X.functionField ≃+* K), (∀ a, e (section_ring_hom t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K),
    atlas_condition 𝒜 ∧ admissible_growth 𝒜 {P | ∃ y ∈ Set.range z, (P : Set K) = e '' stalk_image_subring y}

def transcendental_pullback_existence : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F)
  (φ : C.field) (G : affine_line_cover_data O φ), Transcendental F φ → ∃ i : C.X ⟶ G.X, IsPullback i C.hom G.t (spec O.subtype) ∧
    C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (convex_closure O φ).val.toRingHom ≫ G.a

def valuation_subring_prime_spectrum_characterization : Prop := ∀ (F : Type) [Field F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F) (φ : C.field)
  (G : affine_line_cover_data O φ) (i : C.X ⟶ G.X), i ≫ G.t = C.hom ≫ spec O.subtype →
  C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (convex_closure O φ).val.toRingHom ≫ G.a →
  ∀ (y : C.X) (W : ValuationSubring C.field), W.toSubring = stalk_image_subring y →
    (∀ p : PrimeSpectrum (convex_closure O φ), i y = G.a p ↔ φ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1) ∧
      ∀ p : PrimeSpectrum (convex_closure O φ⁻¹), i y = G.b p ↔ φ⁻¹ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1

def tale_closed_immersion_factorization : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : affine_line_cover_data R φ)
  (J : Ideal (convex_closure R φ)) (s : convex_closure R φ⁻¹ →ₐ[R] R), φ ≠ 0 → Module.Finite R (convex_closure R φ ⧸ J) →
  Algebra.Etale R (convex_closure R φ ⧸ J) → (∀ b, b.1 = φ⁻¹ → s b = 0) → ∃ (Z : Scheme.{0}) (z : Z ⟶ G.X),
    IsClosedImmersion z ∧ Etale (z ≫ G.t) ∧ ∀ y, y ∈ Set.range z ↔
      (∃ p : PrimeSpectrum (convex_closure R φ), J ≤ p.asIdeal ∧ y = G.a p) ∨
        ∃ p : PrimeSpectrum (convex_closure R φ⁻¹), RingHom.ker s ≤ p.asIdeal ∧ y = G.b p

def number_field_finite_place_scheme (Q : ∀ {F : Type} [Field F] [NumberField F] (P : Pair F) (_ : FinitePlace F) (_ : ValuationSubring F)
    (_ : P.C.field →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F) j, (∀ a, a ∈ O ↔ w a ≤ 1) → place_order_condition P.x j → Q P w O j

def pair_property_implies_valuation_condition : Prop := number_field_finite_place_scheme fun P w O j => P.exists_good_base_change O → exists_specialization_with_unramified_quotient P.C.genus_2 w.1 O j (existence_valuation_subring_bundle (P.Δ : Set P.C.X))

def valuation_condition_implies_pair_property : Prop := number_field_finite_place_scheme fun P w O j => exists_specialization_with_unramified_quotient P.C.genus_2 w.1 O j (existence_valuation_subring_bundle (P.Δ : Set P.C.X)) → P.exists_good_base_change O

end bounded_height_framework.smooth_proper_integral_curve
