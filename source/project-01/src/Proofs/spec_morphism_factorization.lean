import Mathlib

namespace galois_stabilizer_arithmetic.approximation_spec_factorization

open CategoryTheory AlgebraicGeometry
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {X : Scheme.{0}}

noncomputable abbrev card_product_bound_T (f : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom f)

theorem spec_map_of_ring_hom_comp (f : R →+* S) (g : S →+* T) : card_product_bound_T (g.comp f) = card_product_bound_T g ≫ card_product_bound_T f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem spec_map_injective_approximation_spec_factorization {f g : R →+* S} (h : card_product_bound_T f = card_product_bound_T g) : f = g :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem extension_exists (h : Spec (.of S) ⟶ Spec (.of R)) : ∃ f : R →+* S, h = card_product_bound_T f := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective h
  exact ⟨f.hom, rfl⟩

variable (ι : Spec (.of R) ⟶ X) [IsOpenImmersion ι]

theorem spec_map_cancel_right {w w' : R →+* S} (h : card_product_bound_T w ≫ ι = card_product_bound_T w' ≫ ι) : w = w' :=
  spec_map_injective_approximation_spec_factorization ((cancel_mono ι).1 h)

theorem Lp_has_measurable_rep (h : Spec (.of S) ⟶ X) (H : Set.range h ⊆ Set.range ι) :
    ∃ w : R →+* S, h = card_product_bound_T w ≫ ι := by
  obtain ⟨w, hw⟩ := extension_exists (IsOpenImmersion.lift ι h H)
  exact ⟨w, by rw [← hw, IsOpenImmersion.lift_fac]⟩

theorem spec_map_factorization_local_ring [IsLocalRing S] (h : Spec (.of S) ⟶ X)
    (H : h (IsLocalRing.closedPoint S) ∈ Set.range ι) : ∃ w : R →+* S, h = card_product_bound_T w ≫ ι := by
  refine Lp_has_measurable_rep ι h ?_
  rintro _ ⟨q, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint q).map h.continuous).mem_open
    ι.isOpenEmbedding.isOpen_range H

theorem adjoin_inverse_eval (h : Spec (.of S) ⟶ X) (f : S)
    (H : ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → h q ∈ Set.range ι) :
    ∃ (g : R → S) (k : R → ℕ), ∀ (Ω : Type) [Field Ω] (z : S →+* Ω), z f ≠ 0 →
      ∃ w : R →+* Ω, card_product_bound_T z ≫ h = card_product_bound_T w ≫ ι ∧ ∀ a, w a * z f ^ k a = z (g a) := by
  obtain ⟨ρ, hρ⟩ := Lp_has_measurable_rep ι (card_product_bound_T (algebraMap S (Localization.Away f)) ≫ h) (by
    rintro _ ⟨q, rfl⟩
    exact H _ ((PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩))
  choose k g hg using fun a => IsLocalization.Away.surj f (ρ a)
  refine ⟨g, k, fun Ω _ z hz => ⟨(IsLocalization.Away.lift f hz.isUnit).comp ρ, ?_, fun a => ?_⟩⟩
  · rw [spec_map_of_ring_hom_comp, Category.assoc, ← hρ, ← Category.assoc, ← spec_map_of_ring_hom_comp, IsLocalization.Away.lift_comp]
  · simpa using congrArg (IsLocalization.Away.lift f hz.isUnit) (hg a)

theorem basic_open_cover_via_surjection {μ : S →+* T} (hμ : Function.Surjective μ) {V : Set (PrimeSpectrum S)}
    (hV : IsOpen V) (h : ∀ q, PrimeSpectrum.comap μ q ∈ V) :
    ∃ f, μ f = 1 ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hV.isClosed_compl
  have h1 : I.map μ = ⊤ := by
    by_contra h1
    obtain ⟨q, h2, h3⟩ := Ideal.exists_le_maximal _ h1
    exact (hI.ge (Ideal.map_le_iff_le_comap.1 h3) : PrimeSpectrum.comap μ ⟨q, h2.isPrime⟩ ∈ Vᶜ) (h _)
  obtain ⟨f, h2, h3⟩ := (Ideal.mem_map_iff_of_surjective μ hμ).1 ((Ideal.eq_top_iff_one _).1 h1)
  exact ⟨f, h3, fun q hq => by_contra fun h4 => hq (hI.le h4 h2)⟩

theorem basic_open_witness {V : Set (PrimeSpectrum S)} (hV : IsOpen V) {q : PrimeSpectrum S}
    (h : q ∈ V) : ∃ f, f ∉ q.asIdeal ∧ ∀ q : PrimeSpectrum S, f ∉ q.asIdeal → q ∈ V := by
  obtain ⟨_, ⟨f, rfl⟩, h1, h2⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h hV
  exact ⟨f, h1, fun q hq => h2 hq⟩

structure refined_local_solution_data {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra M R]
  ι : Spec (.of R) ⟶ X
  [injective_linear_preserves_rank : IsOpenImmersion ι]
  comp : ι ≫ s = card_product_bound_T (algebraMap M R)
  n : ℕ
  x : Fin n → R
  gen : Algebra.adjoin M (Set.range x) = ⊤

attribute [instance] refined_local_solution_data.ring refined_local_solution_data.alg refined_local_solution_data.injective_linear_preserves_rank

theorem exists_nonempty_level {M : Type} [CommRing M] (s : X ⟶ Spec (.of M)) [IsProper s] :
    ∃ (J : Type) (_ : Finite J) (C : J → refined_local_solution_data s), ∀ y, ∃ j, y ∈ Set.range (C j).ι := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have h : ∀ y : X, ∃ C : refined_local_solution_data s, y ∈ Set.range C.ι := fun y => by
    obtain ⟨R, ι, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := y) trivial
    obtain ⟨a, ha⟩ := extension_exists (R := M) (S := R) (ι ≫ s)
    have h1 : LocallyOfFiniteType (card_product_bound_T a) := ha ▸ inferInstance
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

theorem gen_sub_iterate {M Ω : Type} [CommRing M] [Field Ω] (s : X ⟶ Spec (.of M)) [IsProper s]
    (O : ValuationSubring Ω) (a : M →+* O) (P : Spec (.of Ω) ⟶ X)
    (h : P ≫ s = card_product_bound_T (O.subtype.comp a)) : ∃ Q : Spec (.of O) ⟶ X, P = card_product_bound_T O.subtype ≫ Q := by
  have h1 : ValuativeCriterion.Existence s :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ s (inferInstanceAs (UniversallyClosed s))).1
  obtain ⟨l, h2, -⟩ := (h1 ⟨O, Ω, P, card_product_bound_T a, ⟨h.trans (spec_map_of_ring_hom_comp _ _)⟩⟩).exists_lift
  exact ⟨l, h2.symm⟩

end galois_stabilizer_arithmetic.approximation_spec_factorization
