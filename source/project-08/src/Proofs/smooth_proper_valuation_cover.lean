import Proofs.dvr_atlas_formal_model

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 CategoryTheory AlgebraicGeometry

abbrev spec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom f)

structure affine_line_cover_data (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K) : Type 1 where
  X : Scheme.{0}
  t : X ⟶ Spec (.of R)
  a : Spec (.of (convex_closure R φ)) ⟶ X
  b : Spec (.of (convex_closure R φ⁻¹)) ⟶ X
  is_open_immersion_2 : IsOpenImmersion a
  is_open_immersion : IsOpenImmersion b
  cover : Set.range a ∪ Set.range b = Set.univ
  commuting_matrix_entry_bound_lie_lattice_entry_bounds : a ≫ t = spec (algebraMap R _)
  b_factors_through_t : b ≫ t = spec (algebraMap R _)
  meet : IsPullback (spec (Subalgebra.inclusion (le_sup_left (b := convex_closure R φ⁻¹))).toRingHom)
    (spec (Subalgebra.inclusion (le_sup_right (a := convex_closure R φ))).toRingHom) a b

def special_inverse_set : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) [IsProper t]
  (W : ValuationSubring X.functionField), (∀ a, kernel_derivation_subfield t a ∈ W) → ∃! x : X, unit_closed_subset W (stalk_subring_function_field x)

def generic_point_open_characterization : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) (U : X.Opens),
  genericPoint X ∈ U → (∀ a, kernel_derivation_subfield t a ∈ automorphic_product_span U) ∧ (∀ f, f ∈ automorphic_product_span U ↔ ∀ x ∈ U, f ∈ stalk_subring_function_field x) ∧
    (IsAffineOpen U → (∀ x ∈ U, ∀ f ∈ stalk_subring_function_field x, ∃ s ∈ automorphic_product_span U, s ≠ 0 ∧ s⁻¹ ∈ stalk_subring_function_field x ∧ s * f ∈ automorphic_product_span U) ∧
      ∀ W : ValuationSubring X.functionField, automorphic_product_span U ⊆ W → ∃ x ∈ U, unit_closed_subset W (stalk_subring_function_field x))

def derivation_jacobian_etale : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] (e : X.functionField ≃+* K),
  (∀ a, e (kernel_derivation_subfield t a) = algebraMap R K a) → ∀ x : X, ∃ (U : X.Opens) (B : Subalgebra R K) (z : K), x ∈ U ∧
    IsAffineOpen U ∧ (B : Set K) = e '' automorphic_product_span U ∧ chart_covering_bijection B z

def smooth_proper_covering_family : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (e : X.functionField ≃+* K),
  (∀ a, e (kernel_derivation_subfield t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K), atlas_condition 𝒜

def dvr_smooth_pullback_predicate (P : ∀ {F : Type} [Field F] (C : smooth_proper_integral_curve F) (O : ValuationSubring F) (𝒳 : Scheme.{0})
    (_ : 𝒳 ⟶ Spec (.of O)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (F : Type) [Field F] (C : smooth_proper_integral_curve F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t → IsPullback i C.hom t (spec O.subtype) → P C O 𝒳 t i

def existence_of_special_pair : Prop := dvr_smooth_pullback_predicate fun {F} _ C O 𝒳 t i => IsOpenImmersion i ∧ ∃ (_ : IsIntegral 𝒳)
  (e : 𝒳.functionField ≃+* C.field), ∀ a : O, e (kernel_derivation_subfield t a) = algebraMap F C.field a

def smooth_rel_dim1_property : Prop := dvr_smooth_pullback_predicate fun _ _ _ t _ => SmoothOfRelativeDimension 1 t

def curve_valuation_bijection : Prop := ∀ (F : Type) [Field F] (C : smooth_proper_integral_curve F), transcendental_extension_field_extension_valuation F C.field ∧
  ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W}, ∀ x, (e x).1.toSubring = stalk_subring_function_field x ∧
    ((e x).1 ≠ ⊤ → IsClosed {x} ∧ x ≠ genericPoint C.X)

def algebraic_element_lifts : Prop := ∀ (F : Type) [Field F] (C : smooth_proper_integral_curve F) (f : C.field), IsAlgebraic F f →
  ∃ c, algebraMap F C.field c = f

def number_field_p_adic_transfer : Prop := ∀ (F : Type) [Field F] (C : smooth_proper_integral_curve F),
  ∃ e : C.valuation_data_diophantine_approximation_framework_2 ≃ option_eval_helper F C.field, ∀ x, (e x).1.toSubring = stalk_subring_function_field x.sequence_term

def intersection_subalgebra_decomposition : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : smooth_proper_integral_curve F) (U V : C.X.Opens), C.is_affine_cover_pair U V →
  ∃ A B : Subalgebra F C.field, covering_pair_property A B ∧ C.section_space_on_open U = A.toSubmodule ∧ C.section_space_on_open V = B.toSubmodule ∧
    C.section_space_on_open (U ⊓ V) = (A ⊔ B).toSubmodule

def main_implication_framework : Prop := ∀ (F : Type) [Field F] (C C' : smooth_proper_integral_curve F) (e : C'.field →ₐ[F] C.field), ∃ f : C.X ⟶ C'.X,
  f ≫ C'.hom = C.hom ∧ C.X.fromSpecStalk (genericPoint C.X) ≫ f =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C'.X.fromSpecStalk (genericPoint C'.X)

def integral_closure_sup_open_immersion : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 →
  (∀ f, f ∈ convex_closure R φ ⊔ convex_closure R φ⁻¹ ↔ ∃ n : ℕ, φ ^ n * f ∈ convex_closure R φ) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_left (a := convex_closure R φ) (b := convex_closure R φ⁻¹))).toRingHom) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_right (a := convex_closure R φ) (b := convex_closure R φ⁻¹))).toRingHom)

def field_structure_main_convergence : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 → Nonempty (affine_line_cover_data R φ)

def cover_base_separated_field_extension_valuation_3 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : affine_line_cover_data R φ), IsSeparated G.t

def proper_smooth_transfer : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : affine_line_cover_data R φ), φ ≠ 0 →
  ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) →
    IsProper G.t) ∧ ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth R (convex_closure R ψ)) → Smooth G.t)

def valuation_pullback_existence : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (φ : K)
  (G : affine_line_cover_data O φ), φ ≠ 0 → ∃ (G' : affine_line_cover_data F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype)

def integrality_and_tensor_domain_lemmas : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : affine_line_cover_data F φ),
  purely_transcendental F K → Transcendental F φ → GeometricallyIntegral G.t

def transcendental_canonical_model : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : affine_line_cover_data F φ),
  purely_transcendental F K → Transcendental F φ → ∃ (C : smooth_proper_integral_curve F) (e : C.X ≅ G.X), e.hom ≫ G.t = C.hom ∧
    Nonempty (C.field ≃ₐ[F] K) ∧ ∃ U V, C.is_affine_cover_pair U V

def counting_function_height_spectrum : Prop := ∀ (g r : ℕ) (ε B : ℝ), height_bound_main_field_extension_valuation g r ε B ↔ main_height_bound_statement_height_bound_conjectures_3 g r ε B

def finite_family_classification : Prop := ∀ (F ι : Type) [Field F] [Finite ι] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)],
  ∃ (n : ℕ) (C : Fin n → smooth_proper_integral_curve F), n ≤ Nat.card ι ∧ ∀ (C' : smooth_proper_integral_curve F) (i : ι), Nonempty (C'.field ≃ₐ[F] K i) →
    ∃ j, C'.is_isomorphic (C j)

end bounded_height_framework.smooth_proper_integral_curve
