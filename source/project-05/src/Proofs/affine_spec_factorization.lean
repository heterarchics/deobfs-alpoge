import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder

namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme.Affine

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev affine_spec_map (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem affine_spec_map_comp (f : R →+* S) (g : S →+* T) :
    affine_spec_map (g.comp f) = affine_spec_map g ≫ affine_spec_map f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem affine_spec_map_injective {f g : R →+* S} (h : affine_spec_map f = affine_spec_map g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem affine_spec_morphism_surjective (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = affine_spec_map f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem affine_spec_map_cancel {w w' : R →+* S}
    (h : affine_spec_map w ≫ ι = affine_spec_map w' ≫ ι) : w = w' :=
  affine_spec_map_injective ((cancel_mono ι).1 h)

theorem affine_spec_factorization (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = affine_spec_map w ≫ ι := by
  obtain ⟨w, hw⟩ := affine_spec_morphism_surjective (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem affine_spec_local_factorization [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = affine_spec_map w ≫ ι := by
  refine affine_spec_factorization ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem affine_spec_localized_factorization (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, affine_spec_map z ≫ h = affine_spec_map w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ :=
    affine_spec_factorization ι (affine_spec_map (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [affine_spec_map_comp, Category.assoc, ← hρ, ← Category.assoc, ← affine_spec_map_comp,
      IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem open_set_preimage_element {μ : S →+* T} (hμ : Function.Surjective μ)
    {V : Set (PrimeSpectrum S)}
    (hV : IsOpen V) (h : ∀ q, PrimeSpectrum.comap μ q ∈ V) :
    ∃ f, μ f = 1 ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hV.isClosed_compl
  have h1 : I.map μ = ⊤ := by
    by_contra h1
    obtain ⟨q, h2, h3⟩ := Ideal.exists_le_maximal _ h1
    exact (hI.ge (Ideal.map_le_iff_le_comap.1 h3) : PrimeSpectrum.comap μ ⟨q, h2.isPrime⟩ ∈ Vᶜ)
      (h _)
  obtain ⟨f, h2, h3⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).1 ((Ideal.eq_top_iff_one _).1 h1)
  exact ⟨f, h3, fun q hq => by_contra fun h4 => hq (hI.le h4 h2)⟩

theorem basic_open_cover {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure affine_chart_data_affine_approximation_torsion_lifts {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [derivative_injectivity : IsOpenImmersion ι]
  comp : ι ≫ s = affine_spec_map (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] affine_chart_data_affine_approximation_torsion_lifts.ring affine_chart_data_affine_approximation_torsion_lifts.alg affine_chart_data_affine_approximation_torsion_lifts.derivative_injectivity

theorem proper_cover_by_affine_charts {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → affine_chart_data_affine_approximation_torsion_lifts s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : affine_chart_data_affine_approximation_torsion_lifts s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := affine_spec_morphism_surjective (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (affine_spec_map a) := ha ▸ inferInstance
    let _ := a.toAlgebra
    have h2 : Algebra.FiniteType M R :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
    obtain ⟨t, ht⟩ := h2.out
    refine ⟨⟨R, ι, ha, t.card, fun i => t.equivFin.symm i, ?_⟩, hy⟩
    rw [← ht]
    congr 1
    ext z
    exact ⟨fun ⟨i, e⟩ => e ▸ (t.equivFin.symm i).2, fun hz => ⟨t.equivFin ⟨z, hz⟩, by simp⟩⟩
  choose C hC using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => Set.range (C y).ι)
    (fun y => (C y).ι.isOpenEmbedding.isOpen_range) fun y _ => Set.mem_iUnion.2 ⟨y, hC y⟩
  refine ⟨t, inferInstance, fun j => C j, fun y => ?_⟩
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨⟨j, hj⟩, h⟩

theorem valuation_ring_lifting_affine_approximation_torsion_lifts {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M))
    [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = affine_spec_map (O.subtype.comp a)) :
      ∃ Q : Spec (.of O) ⟶ X, P = affine_spec_map O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, affine_spec_map a, ⟨h.trans (affine_spec_map_comp _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end multivariate_polynomial_homogeneous.proper_integral_group_scheme.Affine

namespace multivariate_polynomial_homogeneous.galois_scheme_definitions

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def fixing_subgroup_galois_scheme_definitions (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev algebraic_closure_Q_galois_scheme_definitions := AlgebraicClosure ℚ

abbrev intermediate_field_Q_galois_scheme_definitions := IntermediateField ℚ algebraic_closure_Q_galois_scheme_definitions

noncomputable abbrev intermediate_field_degree_as_set_function (k : intermediate_field_Q_galois_scheme_definitions) := fixing_subgroup_galois_scheme_definitions (k : Set algebraic_closure_Q_galois_scheme_definitions)

def padic_power_compatibility {p : ℕ} [Fact p.Prime] (e : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p) (q : ℕ) (g : RingAut algebraic_closure_Q_galois_scheme_definitions) :
    Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure proper_integral_group_obj (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] proper_integral_group_obj.grp proper_integral_group_obj.proper proper_integral_group_obj.integral

section valuation_subring_bundle
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev spec_map_of_ring_hom_galois_scheme_definitions (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev over_spec_of_ring_hom (i : F →+* R) : Over (Spec (.of F)) := Over.mk (spec_map_of_ring_hom_galois_scheme_definitions i)

noncomputable def over_morphism_from_compatible_hom_galois_scheme_definitions {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    over_spec_of_ring_hom i' ⟶ over_spec_of_ring_hom i :=
  Over.homMk (spec_map_of_ring_hom_galois_scheme_definitions ψ) (by
    simp only [Over.mk_hom, spec_map_of_ring_hom_galois_scheme_definitions, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end valuation_subring_bundle

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : proper_integral_group_obj F) : IsCommMonObj A.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def points_over_algebra (A : proper_integral_group_obj F) (i : F →+* R) : Type := Additive (over_spec_of_ring_hom i ⟶ A.X)

open MonObj in
noncomputable instance (A : proper_integral_group_obj F) (i : F →+* R) : AddCommGroup (points_over_algebra A i) :=
  inferInstanceAs (AddCommGroup (Additive (over_spec_of_ring_hom i ⟶ A.X)))

def points_over_algebra.to_monoid_hom {A : proper_integral_group_obj F} {i : F →+* R} (P : points_over_algebra A i) :
    over_spec_of_ring_hom i ⟶ A.X := Additive.toMul P

noncomputable def points_over_algebra.to_left_component {A : proper_integral_group_obj F} {i : F →+* R}
    (P : points_over_algebra A i) : Spec (.of R) ⟶ A.X.left :=
  P.to_monoid_hom.left

theorem points_over_algebra.ext {A : proper_integral_group_obj F} {i : F →+* R} {P Q : points_over_algebra A i}
    (h : P.to_left_component = Q.to_left_component) : P = Q :=
  Over.OverMorphism.ext (f := P.to_monoid_hom) (g := Q.to_monoid_hom) h

noncomputable def points_over_algebra.points_map_galois_scheme_definitions (A : proper_integral_group_obj F) {i : F →+* R} {i' : F →+* R'}
    (ψ : R →+* R')
    (h : ψ.comp i = i') : points_over_algebra A i →+ points_over_algebra A i' where
  toFun P := Additive.ofMul (over_morphism_from_compatible_hom_galois_scheme_definitions ψ h ≫ P.to_monoid_hom)
  map_zero' := MonObj.comp_one (over_morphism_from_compatible_hom_galois_scheme_definitions ψ h)
  map_add' P Q := MonObj.comp_mul (over_morphism_from_compatible_hom_galois_scheme_definitions ψ h) P.to_monoid_hom Q.to_monoid_hom

noncomputable def topological_krull_dim (A : proper_integral_group_obj F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : intermediate_field_Q_galois_scheme_definitions}

abbrev admissible_prime_spectrum (A : proper_integral_group_obj K) : Type := points_over_algebra A (algebraMap K algebraic_closure_Q_galois_scheme_definitions)

theorem galois_ringhom_compat_algebra_map (g : intermediate_field_degree_as_set_function K) :
    (g.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions).comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions) = algebraMap K algebraic_closure_Q_galois_scheme_definitions :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : proper_integral_group_obj K) :
    DistribMulAction (intermediate_field_degree_as_set_function K) (admissible_prime_spectrum A) where
  smul g P := points_over_algebra.points_map_galois_scheme_definitions A (g.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) (galois_ringhom_compat_algebra_map g) P
  one_smul P := by
    apply points_over_algebra.ext
    show spec_map_of_ring_hom_galois_scheme_definitions (RingHom.id algebraic_closure_Q_galois_scheme_definitions) ≫ P.to_left_component = _
    simp [spec_map_of_ring_hom_galois_scheme_definitions]
  mul_smul g h P := by
    apply points_over_algebra.ext
    show spec_map_of_ring_hom_galois_scheme_definitions ((g.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions).comp (h.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions)) ≫ P.to_left_component =
      spec_map_of_ring_hom_galois_scheme_definitions (g.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) ≫ spec_map_of_ring_hom_galois_scheme_definitions (h.1 : algebraic_closure_Q_galois_scheme_definitions →+* algebraic_closure_Q_galois_scheme_definitions) ≫ P.to_left_component
    simp [spec_map_of_ring_hom_galois_scheme_definitions]
  smul_zero g := map_zero (points_over_algebra.points_map_galois_scheme_definitions A _ (galois_ringhom_compat_algebra_map g))
  smul_add g := map_add (points_over_algebra.points_map_galois_scheme_definitions A _ (galois_ringhom_compat_algebra_map g))

abbrev height_one_spectrum_of_ring_of_integers (K : intermediate_field_Q_galois_scheme_definitions) := HeightOneSpectrum (𝓞 K)

structure prime_above_structure (w : height_one_spectrum_of_ring_of_integers K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : algebraic_closure_Q_galois_scheme_definitions)‖ < 1

attribute [instance] prime_above_structure.prime

def rational_integer_in_ideal (w : height_one_spectrum_of_ring_of_integers K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def galois_element_has_trivial_decomposition_group (w : height_one_spectrum_of_ring_of_integers K) (g : intermediate_field_degree_as_set_function K) : Prop :=
  ∃ E : prime_above_structure w, padic_power_compatibility E.e 1 g.1

def galois_action_trivial_on_torsion_free (A : proper_integral_group_obj K) (w : height_one_spectrum_of_ring_of_integers K) (g : intermediate_field_degree_as_set_function K) : Prop :=
  ∀ (n : ℕ) (P : admissible_prime_spectrum A), ¬ rational_integer_in_ideal w n → n • P = 0 → g • P = P

def torsion_fixed_by_automorphism (A : proper_integral_group_obj K) (w : height_one_spectrum_of_ring_of_integers K) : Prop :=
  ∀ g, galois_element_has_trivial_decomposition_group w g → galois_action_trivial_on_torsion_free A w g

open Classical in
noncomputable def eval_rational_function {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure coordinate_chart_differentiability_structure {F : intermediate_field_Q_galois_scheme_definitions} {X : proper_integral_group_obj F} {σ : F →+* ℂ} {I : Type}
    [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ points_over_algebra X σ) : Prop where
  surj : Function.Surjective u
  gaussians_is_gaussian : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).to_left_component ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => eval_rational_function (u z).to_left_component V s) {z | ⊤ ≤ (u z).to_left_component ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).to_left_component ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => eval_rational_function (u z).to_left_component U (t i)) (ContinuousLinearMap.id ℂ (I →
    ℂ)) 0

end multivariate_polynomial_homogeneous.galois_scheme_definitions
