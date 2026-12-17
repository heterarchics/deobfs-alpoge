import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.smooth_morphism_conditions
import Background.ideal_sheaf_pullback_5
import Background.affine_open_neighborhoods
import Background.ideal_sheaf_localization
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.smooth_closed_immersion
import Background.atlas_chart_immersions
import Background.ideal_sheaf_comap_map
import Background.divisor_cover_construction
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

abbrev trivial_resolution_data (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) : torsion_data.{u} :=
  { base := k, scheme := Y, stratum_inclusion := q, ideal := J, mult := 1, boundary := [] }

@[simp] theorem blowup_scheme_eq_original (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (trivial_resolution_data k Y q J).scheme = Y := rfl

@[simp] theorem blowup_structure_map_eq_q (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (trivial_resolution_data k Y q J).stratum_inclusion = q := rfl

@[simp] theorem blowup_ideal_eq_J (k : Type u) [Field k] (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (J : Y.IdealSheafData) :
    (trivial_resolution_data k Y q J).ideal = J := rfl

def has_affine_chart_cover {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ x : X', ∃ (W : X'.Opens) (_ : x ∈ W) (n : ℕ), Nonempty (tale_chart_data p W n)

private theorem ideal_sheaf_data_of_ideal_monotone {X : Scheme.{u}} {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) :
    AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop I ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop J := by
  intro U
  exact Ideal.map_mono h

theorem tale_chart_data.chart_function_monotone_in_finset {Y : Scheme.{u}} {k : Type u} [Field k]
    {p : Y ⟶ Spec (CommRingCat.of k)} {U : Y.Opens} {m : ℕ} (ch : tale_chart_data p U m)
    {S S' : Finset (Fin m)} (h : S ⊆ S') :
    ch.pullback_ideal S ≤ ch.pullback_ideal S' := by
  simp only [tale_chart_data.pullback_ideal_eq, coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3]
  apply Scheme.IdealSheafData.comap_mono
  apply ideal_sheaf_data_of_ideal_monotone
  apply Ideal.span_mono
  rintro x ⟨i, hi, rfl⟩
  exact ⟨i, Finset.mem_coe.mpr (h (Finset.mem_coe.mp hi)), rfl⟩

private theorem closed_immersion_ker_support_eq_range_ideal_sheaf_smooth_resolution_2 {X X' : Scheme.{u}} (τ : X ⟶ X') [IsClosedImmersion τ] :
    (↑(Scheme.Hom.ker τ).support : Set X') = Set.range τ.base := by
  have h1 : ∀ z, ((ideal_sheaf_smooth_resolution.closed_immersion_ker_isomorphic_to_source τ).hom ≫ τ).base z
      = (Scheme.Hom.ker τ).subschemeι.base z := by
    intro z
    rw [ideal_sheaf_smooth_resolution.closed_immersion_ker_iso_composed_with_f τ]
  have h2 : ∀ x, ((ideal_sheaf_smooth_resolution.closed_immersion_ker_isomorphic_to_source τ).inv ≫ (Scheme.Hom.ker τ).subschemeι).base x
      = τ.base x := by
    intro x
    rw [ideal_sheaf_smooth_resolution.closed_immersion_ker_iso_inverse_composed τ]
  rw [← Scheme.IdealSheafData.range_subschemeι]
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    exact ⟨(ideal_sheaf_smooth_resolution.closed_immersion_ker_isomorphic_to_source τ).hom.base z, h1 z⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨(ideal_sheaf_smooth_resolution.closed_immersion_ker_isomorphic_to_source τ).inv.base x, h2 x⟩

theorem ker_is_top_outside_image {X X' : Scheme.{u}} (τ : X ⟶ X')
    [IsClosedImmersion τ] (U : X'.Opens) (h : ∀ x : X, τ.base x ∉ U) :
    ideal_sheaf_data_restrict τ.ker U = ⊤ := by
  rw [ideal_sheaf_data_restrict_eq_comap, Scheme.IdealSheafData.eq_top_iff_support_empty, comap_support_equals_preimage,
    closed_immersion_ker_support_eq_range_ideal_sheaf_smooth_resolution_2 τ]
  refine Set.subset_empty_iff.mp ?_
  rintro y ⟨x, hx⟩
  refine absurd ?_ (h x)
  rw [hx]
  exact y.2

structure codim_c_chart_data {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) : Type u where
  open_cover_sets : X'.Opens
  is_affine_open_3 : IsAffineOpen open_cover_sets
  codim : ℕ
  adjoin_subalgebra : tale_chart_data p open_cover_sets codim
  finset_indices : Finset (Fin codim)
  card_eq_c : finset_indices.card = c
  coord : Fin codim
  embedded_generator_in_degree_one : coord ∈ finset_indices
  h_restrict_eq_pullback : ideal_sheaf_data_restrict τ.ker open_cover_sets = adjoin_subalgebra.pullback_ideal finset_indices

private theorem chart_restrict_comap {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (ch : tale_chart_data p U m)
    (h : V ≤ U) (S : Finset (Fin m)) :
    (ch.flatness_restrict h).pullback_ideal S = (ch.pullback_ideal S).comap (X.homOfLE h) := by
  simp only [tale_chart_data.pullback_ideal_eq, tale_chart_data.tale_chart_restrict_map_eq]
  rw [Scheme.IdealSheafData.comap_comp]

theorem codim_c_chart_cover_exists {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (c : ℕ) (hc : 1 ≤ c)
    (hcodim : constant_rank_condition p τ c) :
    ∀ x : X, ∃ A : codim_c_chart_data p τ c, τ.base x ∈ A.open_cover_sets := by
  intro x
  obtain ⟨U, hxU, m, ch, S, hcard, existence_of_differentiable_determinant_function⟩ := hcodim x
  obtain ⟨V, hxV, hVU⟩ := AlgebraicGeometry.Scheme.exists_smaller_affine_open_contained_in_open hxU
  have nonempty_set : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨j, hj⟩ := nonempty_set
  refine ⟨⟨(V : X'.Opens), V.2, m, ch.flatness_restrict hVU, S, hcard, j, hj, ?_⟩, hxV⟩
  rw [ideal_sheaf_localization_compat (Scheme.Hom.ker τ) hVU, existence_of_differentiable_determinant_function,
    chart_restrict_comap ch hVU S]

structure disjoint_open_chart_data {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') : Type u where
  open_cover_sets : X'.Opens
  is_affine_open_3 : IsAffineOpen open_cover_sets
  codim : ℕ
  adjoin_subalgebra : tale_chart_data p open_cover_sets codim
  not_mem : ∀ x : X, τ.base x ∉ open_cover_sets

theorem point_outside_image_in_disjoint_open {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') [IsClosedImmersion τ]
    (flat_graded_quotient : has_affine_chart_cover p) (y : X') (hy : ∀ x : X, τ.base x ≠ y) :
    ∃ F : disjoint_open_chart_data p τ, y ∈ F.open_cover_sets := by
  obtain ⟨W, hy_witness, n, ⟨ch⟩⟩ := flat_graded_quotient y
  have hclosed : IsClosed (Set.range τ.base) := by
    rw [← closed_immersion_ker_support_eq_range_ideal_sheaf_smooth_resolution_2 τ]
    exact (Scheme.Hom.ker τ).support.2
  have hopen : IsOpen ((W : Set X') ∩ (Set.range τ.base)ᶜ) :=
    W.isOpen.inter hclosed.isOpen_compl
  have h_y_not_in_range : y ∉ Set.range τ.base := by
    rintro ⟨x, hx⟩
    exact hy x hx
  set O : X'.Opens := ⟨(W : Set X') ∩ (Set.range τ.base)ᶜ, hopen⟩
  have h_key_input : y ∈ O := Set.mem_inter hy_witness h_y_not_in_range
  obtain ⟨U, hyU, h_formally_rational⟩ := AlgebraicGeometry.Scheme.exists_smaller_affine_open_contained_in_open h_key_input
  have hUW : (U : X'.Opens) ≤ W := by
    intro z hz
    exact (h_formally_rational hz).1
  refine ⟨⟨(U : X'.Opens), U.2, n, ch.flatness_restrict hUW, ?_⟩, hyU⟩
  intro x hx
  exact (h_formally_rational hx).2 ⟨x, rfl⟩

def sum_opens_to_open {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → codim_c_chart_data p τ c) (B : β → disjoint_open_chart_data p τ) : α ⊕ β → X'.Opens
  | Sum.inl a => (A a).open_cover_sets
  | Sum.inr b => (B b).open_cover_sets

@[simp] theorem sum_opens_inl_eq {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → codim_c_chart_data p τ c) (B : β → disjoint_open_chart_data p τ) (a : α) :
    sum_opens_to_open A B (Sum.inl a) = (A a).open_cover_sets := rfl

@[simp] theorem sum_opens_inr_eq {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → codim_c_chart_data p τ c) (B : β → disjoint_open_chart_data p τ) (b : β) :
    sum_opens_to_open A B (Sum.inr b) = (B b).open_cover_sets := rfl

def combine_ideal_sheaf_data {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → codim_c_chart_data p τ c) (B : β → disjoint_open_chart_data p τ) :
    (i : α ⊕ β) → (sum_opens_to_open A B i).toScheme.IdealSheafData
  | Sum.inl a => (A a).adjoin_subalgebra.pullback_ideal {(A a).coord}
  | Sum.inr _ => ⊤

theorem combine_ideal_sheaf_data_inl {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → codim_c_chart_data p τ c) (B : β → disjoint_open_chart_data p τ) (a : α) :
    combine_ideal_sheaf_data A B (Sum.inl a) = (A a).adjoin_subalgebra.pullback_ideal {(A a).coord} := rfl

theorem combine_ideal_sheaf_data_inr {X X' : Scheme.{u}} {k : Type u} [Field k]
    {p : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ} {α : Type v} {β : Type w}
    (A : α → codim_c_chart_data p τ c) (B : β → disjoint_open_chart_data p τ) (b : β) :
    combine_ideal_sheaf_data A B (Sum.inr b) = ⊤ := rfl

structure adapted_cover_data {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X') (I : X.IdealSheafData) (c : ℕ) :
    Type (u + 1) where
  finite_open_cover_data_2 : divisor_cover_construction.finite_open_cover_data (trivial_resolution_data k X' p (pushforward_ideal τ I))
  covers : iSup finite_open_cover_data_2.open_cover_sets = ⊤
  is_affine_open_3 : ∀ i : finite_open_cover_data_2.idx, IsAffineOpen (finite_open_cover_data_2.open_cover_sets i)
  h_cover_exists : ∀ i : finite_open_cover_data_2.idx, ∃ n : ℕ,
    Nonempty (tale_chart_data p (finite_open_cover_data_2.open_cover_sets i) n)
  exists_derivations_with_range_and_nonvanishing_conditions : ∀ i : finite_open_cover_data_2.idx, finite_open_cover_data_2.span_of_evaluated_polys i = ⊤ ∨
    ∃ (n : ℕ) (ch : tale_chart_data p (finite_open_cover_data_2.open_cover_sets i) n) (j : Fin n),
      finite_open_cover_data_2.span_of_evaluated_polys i = ch.pullback_ideal {j}
  adapted : ∀ i : finite_open_cover_data_2.idx,
    (finite_open_cover_data_2.span_of_evaluated_polys i = ⊤ ∧ ∀ x : X, τ.base x ∉ finite_open_cover_data_2.open_cover_sets i) ∨
    ∃ (n : ℕ) (ch : tale_chart_data p (finite_open_cover_data_2.open_cover_sets i) n) (S : Finset (Fin n)) (j : Fin n),
      S.card = c ∧ j ∈ S ∧
        ideal_sheaf_data_restrict τ.ker (finite_open_cover_data_2.open_cover_sets i) = ch.pullback_ideal S ∧
        finite_open_cover_data_2.span_of_evaluated_polys i = ch.pullback_ideal {j}

theorem exists_adapted_cover_data {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : constant_rank_condition p τ c) (flat_graded_quotient : has_affine_chart_cover p) :
    Nonempty (adapted_cover_data p τ I c) := by
  classical
  have q_spec : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of k))) := by
    have h := (AlgebraicGeometry.isAffineOpen_top (Spec (CommRingCat.of k))).isCompact
    rwa [TopologicalSpace.Opens.coe_top] at h
  have deriv_cont_on_2 : IsCompact (Set.univ : Set ↥X') := by
    have h := AlgebraicGeometry.QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ q_spec
    rwa [Set.preimage_univ] at h
  have hcover : ∀ y : ↥X', ∃ q : codim_c_chart_data p τ c ⊕ disjoint_open_chart_data p τ,
      y ∈ sum_opens_to_open (fun a : codim_c_chart_data p τ c => a) (fun b : disjoint_open_chart_data p τ => b) q := by
    intro y
    by_cases hy : ∃ x : ↥X, τ.base x = y
    · obtain ⟨x, hx⟩ := hy
      obtain ⟨A, hA⟩ := codim_c_chart_cover_exists p τ c hc hcodim x
      refine ⟨Sum.inl A, ?_⟩
      rw [← hx]
      exact hA
    · push Not at hy
      obtain ⟨F, hF⟩ := point_outside_image_in_disjoint_open p τ flat_graded_quotient y hy
      exact ⟨Sum.inr F, hF⟩
  have hsub : (Set.univ : Set ↥X') ⊆
      ⋃ q : codim_c_chart_data p τ c ⊕ disjoint_open_chart_data p τ,
        ((sum_opens_to_open (fun a : codim_c_chart_data p τ c => a) (fun b : disjoint_open_chart_data p τ => b) q :
          X'.Opens) : Set ↥X') := by
    intro y _
    obtain ⟨q, hq⟩ := hcover y
    exact Set.mem_iUnion.2 ⟨q, hq⟩
  obtain ⟨t, ht⟩ := deriv_cont_on_2.elim_finite_subcover
    (fun q : codim_c_chart_data p τ c ⊕ disjoint_open_chart_data p τ =>
      ((sum_opens_to_open (fun a : codim_c_chart_data p τ c => a) (fun b : disjoint_open_chart_data p τ => b) q :
        X'.Opens) : Set ↥X'))
    (fun q => (sum_opens_to_open (fun a : codim_c_chart_data p τ c => a) (fun b : disjoint_open_chart_data p τ => b) q).isOpen)
    hsub
  refine ⟨⟨⟨{ q : codim_c_chart_data p τ c ⊕ disjoint_open_chart_data p τ // q ∈ t }, inferInstance,
    fun q => sum_opens_to_open (fun a : codim_c_chart_data p τ c => a) (fun b : disjoint_open_chart_data p τ => b) q.1,
    fun q => combine_ideal_sheaf_data (fun a : codim_c_chart_data p τ c => a)
      (fun b : disjoint_open_chart_data p τ => b) q.1⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · apply TopologicalSpace.Opens.ext
    rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨q, hqt, hq⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨⟨q, hqt⟩, hq⟩
  · rintro ⟨A | F, _⟩
    · exact A.is_affine_open_3
    · exact F.is_affine_open_3
  · rintro ⟨A | F, _⟩
    · exact ⟨A.codim, ⟨A.adjoin_subalgebra⟩⟩
    · exact ⟨F.codim, ⟨F.adjoin_subalgebra⟩⟩
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.codim, A.adjoin_subalgebra, A.coord, rfl⟩
    · exact Or.inl rfl
  · rintro ⟨A | F, _⟩
    · exact Or.inr ⟨A.codim, A.adjoin_subalgebra, A.finset_indices, A.coord, A.card_eq_c, A.embedded_generator_in_degree_one,
        A.h_restrict_eq_pullback, rfl⟩
    · exact Or.inl ⟨rfl, F.not_mem⟩

def choose_adapted_cover_data {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.QuasiCompact p]
    (τ : X ⟶ X') [IsClosedImmersion τ] (I : X.IdealSheafData) (c : ℕ) (hc : 1 ≤ c)
    (hcodim : constant_rank_condition p τ c) (flat_graded_quotient : has_affine_chart_cover p) :
    adapted_cover_data p τ I c :=
  (exists_adapted_cover_data p τ I c hc hcodim flat_graded_quotient).some

namespace adapted_cover_data

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

abbrev proj (C : adapted_cover_data p τ I c) : C.finite_open_cover_data_2.divisor_total_space ⟶ X' :=
  C.finite_open_cover_data_2.divisor_structure_morphism

@[simp] theorem proj_eq_2 (C : adapted_cover_data p τ I c) :
    C.proj = C.finite_open_cover_data_2.divisor_structure_morphism := rfl

theorem is_affine (C : adapted_cover_data p τ I c) : IsAffine C.finite_open_cover_data_2.divisor_total_space :=
  divisor_cover_construction.finite_open_cover_data.is_affine C.finite_open_cover_data_2 C.is_affine_open_3

instance isAffine_instance (C : adapted_cover_data p τ I c) : IsAffine C.finite_open_cover_data_2.divisor_total_space :=
  C.is_affine

theorem quasi_compact_2 (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  divisor_cover_construction.finite_open_cover_data.diagram_composite_quasi_compact C.finite_open_cover_data_2 C.is_affine_open_3

instance quasi_compact_instance (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.QuasiCompact (C.proj ≫ p) :=
  C.quasi_compact_2

theorem smooth_4 (C : adapted_cover_data p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) := by
  have h : AlgebraicGeometry.Smooth C.finite_open_cover_data_2.divisor_structure_morphism :=
    divisor_cover_construction.finite_open_cover_data.diagram_is_smooth C.finite_open_cover_data_2
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.Smooth) C.finite_open_cover_data_2.divisor_structure_morphism p h
    inferInstance

instance smooth_instance (C : adapted_cover_data p τ I c) [AlgebraicGeometry.Smooth p] :
    AlgebraicGeometry.Smooth (C.proj ≫ p) :=
  C.smooth_4

theorem locally_of_finite_type_2 (C : adapted_cover_data p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) := by
  have h1 : AlgebraicGeometry.LocallyOfFiniteType C.proj :=
    divisor_cover_construction.finite_open_cover_data.diagram_morphism_locally_of_finite_type C.finite_open_cover_data_2
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.LocallyOfFiniteType) C.proj p h1
    inferInstance

instance locally_of_finite_type_instance (C : adapted_cover_data p τ I c)
    [AlgebraicGeometry.LocallyOfFiniteType p] :
    AlgebraicGeometry.LocallyOfFiniteType (C.proj ≫ p) :=
  C.locally_of_finite_type_2

theorem proj_compose_eq_target (C : adapted_cover_data p τ I c) :
    ideal_sheaf_smooth_over_field (C.proj ≫ p) C.finite_open_cover_data_2.divisor_ideal_sheaf_data :=
  divisor_cover_construction.finite_open_cover_data.proj_compose_eq_target C.finite_open_cover_data_2 C.exists_derivations_with_range_and_nonvanishing_conditions C.h_cover_exists

theorem proj_surjective_adapted_cover_pullback_factorization (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.Surjective C.proj :=
  divisor_cover_construction.finite_open_cover_data.diagram_morphism_surjective_if_cover_is_top C.finite_open_cover_data_2 C.covers

abbrev pullback_scheme_adapted_cover_pullback_factorization (C : adapted_cover_data p τ I c) : Scheme.{u} :=
  Limits.pullback τ C.proj

abbrev pullback_snd_x (C : adapted_cover_data p τ I c) : C.pullback_scheme_adapted_cover_pullback_factorization ⟶ C.finite_open_cover_data_2.divisor_total_space :=
  Limits.pullback.snd τ C.proj

abbrev pullback_fst_x (C : adapted_cover_data p τ I c) : C.pullback_scheme_adapted_cover_pullback_factorization ⟶ X :=
  Limits.pullback.fst τ C.proj

theorem is_pullback_square_adapted_cover_pullback_factorization (C : adapted_cover_data p τ I c) :
    IsPullback C.pullback_fst_x C.pullback_snd_x τ C.proj :=
  IsPullback.of_hasPullback τ C.proj

theorem pullback_snd_closed_immersion (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.pullback_snd_x := by
  have h : IsClosedImmersion τ := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.IsClosedImmersion) C.is_pullback_square_adapted_cover_pullback_factorization h

instance pullback_snd_is_closed_immersion (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.pullback_snd_x :=
  C.pullback_snd_closed_immersion

theorem pullback_fst_flat (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.Flat C.pullback_fst_x := by
  have h : AlgebraicGeometry.Flat C.proj :=
    divisor_cover_construction.finite_open_cover_data.diagram_morphism_is_flat C.finite_open_cover_data_2
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) C.is_pullback_square_adapted_cover_pullback_factorization.flip h

instance pullback_fst_is_flat (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.Flat C.pullback_fst_x :=
  C.pullback_fst_flat

theorem pullback_fst_smooth (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.Smooth C.pullback_fst_x := by
  have h : AlgebraicGeometry.Smooth C.proj :=
    divisor_cover_construction.finite_open_cover_data.diagram_is_smooth C.finite_open_cover_data_2
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) C.is_pullback_square_adapted_cover_pullback_factorization.flip h

instance pullback_fst_is_smooth (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.Smooth C.pullback_fst_x :=
  C.pullback_fst_smooth

theorem pullback_fst_surjective_adapted_cover_pullback_factorization (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.Surjective C.pullback_fst_x := by
  have h : AlgebraicGeometry.Surjective C.proj := C.proj_surjective_adapted_cover_pullback_factorization
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Surjective) C.is_pullback_square_adapted_cover_pullback_factorization.flip h

instance pullback_fst_is_surjective (C : adapted_cover_data p τ I c) :
    AlgebraicGeometry.Surjective C.pullback_fst_x :=
  C.pullback_fst_surjective_adapted_cover_pullback_factorization

theorem ker_pullback_snd_eq_comap (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.pullback_snd_x = τ.ker.comap C.proj := by
  have hq : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have hq' : AlgebraicGeometry.QuasiCompact C.pullback_snd_x :=
    quasi_compact_pullback_desc C.is_pullback_square_adapted_cover_pullback_factorization
  have hf : AlgebraicGeometry.Flat C.proj :=
    divisor_cover_construction.finite_open_cover_data.diagram_morphism_is_flat C.finite_open_cover_data_2
  exact pullback_ker_comap_eq C.is_pullback_square_adapted_cover_pullback_factorization

theorem factors_through_subscheme (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    ∃ f : C.pullback_scheme_adapted_cover_pullback_factorization ⟶ C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subscheme,
      f ≫ C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι = C.pullback_snd_x := by
  have hle : C.finite_open_cover_data_2.divisor_ideal_sheaf_data ≤ Scheme.Hom.ker C.pullback_snd_x := by
    have existence_of_differentiable_determinant_function : Scheme.Hom.ker C.pullback_snd_x
        = (Scheme.Hom.ker τ).comap C.finite_open_cover_data_2.divisor_structure_morphism := C.ker_pullback_snd_eq_comap
    rw [existence_of_differentiable_determinant_function]
    refine divisor_cover_construction.finite_open_cover_data.ideal_sheaf_data_le_of_diagram C.finite_open_cover_data_2 ?_
    intro i
    have e1 : C.finite_open_cover_data_2.divisor_ideal_sheaf_data.comap (C.finite_open_cover_data_2.chart_inclusion i)
        = C.finite_open_cover_data_2.span_of_evaluated_polys i :=
      divisor_cover_construction.finite_open_cover_data.atlas_ideal_sheaf_comap_via_global C.finite_open_cover_data_2 i
    have e2 : ((Scheme.Hom.ker τ).comap C.finite_open_cover_data_2.divisor_structure_morphism).comap
          (C.finite_open_cover_data_2.chart_inclusion i)
        = ideal_sheaf_data_restrict (Scheme.Hom.ker τ) (C.finite_open_cover_data_2.open_cover_sets i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        divisor_cover_construction.finite_open_cover_data.atlas_chart_composite_factors_through_subscheme, ideal_sheaf_data_restrict_eq_comap]
    rw [e1, e2]
    rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, h_mem_filter_5, h_card, hloc⟩
    · exact le_of_eq (htop.trans (ker_is_top_outside_image τ _ hnot).symm)
    · rw [hloc, h_card]
      exact ch.chart_function_monotone_in_finset (Finset.singleton_subset_iff.mpr h_mem_filter_5)
  have hle' : Scheme.Hom.ker C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι
      ≤ Scheme.Hom.ker C.pullback_snd_x := by
    rwa [Scheme.IdealSheafData.ker_subschemeι]
  exact ⟨IsClosedImmersion.lift C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι C.pullback_snd_x hle',
    IsClosedImmersion.lift_fac C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι C.pullback_snd_x hle'⟩

def closed_immersion_factorization_morphism (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    C.pullback_scheme_adapted_cover_pullback_factorization ⟶ C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subscheme :=
  (C.factors_through_subscheme).choose

theorem closed_immersion_factorization_commutes (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    C.closed_immersion_factorization_morphism ≫ C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι = C.pullback_snd_x :=
  (C.factors_through_subscheme).choose_spec

theorem closed_immersion_factorization_universal (C : adapted_cover_data p τ I c) [IsClosedImmersion τ]
    {Z : Scheme.{u}} (h : C.finite_open_cover_data_2.divisor_total_space ⟶ Z) :
    C.closed_immersion_factorization_morphism ≫ C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι ≫ h = C.pullback_snd_x ≫ h := by
  rw [← Category.assoc, C.closed_immersion_factorization_commutes]

private theorem factorization_composed_with_inclusion_is_closed_immersion (C : adapted_cover_data p τ I c)
    [IsClosedImmersion τ] :
    IsClosedImmersion (C.closed_immersion_factorization_morphism ≫ C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι) := by
  rw [C.closed_immersion_factorization_commutes]
  infer_instance

theorem factorization_is_closed_immersion (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.closed_immersion_factorization_morphism := by
  have := factorization_composed_with_inclusion_is_closed_immersion C
  exact AlgebraicGeometry.IsClosedImmersion.of_comp C.closed_immersion_factorization_morphism
    C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι

instance factorization_is_closed_immersion_instance (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    IsClosedImmersion C.closed_immersion_factorization_morphism :=
  C.factorization_is_closed_immersion

def ideal_sheaf_data_pullback_adapted_cover_pullback_factorization (C : adapted_cover_data p τ I c) : C.finite_open_cover_data_2.divisor_total_space.IdealSheafData :=
  (pushforward_ideal τ I).comap C.proj

theorem ideal_sheaf_data_pullback_eq_adapted_cover_pullback_factorization (C : adapted_cover_data p τ I c) :
    C.ideal_sheaf_data_pullback_adapted_cover_pullback_factorization = (pushforward_ideal τ I).comap C.proj := rfl

def ideal_sheaf_data_on_subscheme (C : adapted_cover_data p τ I c) :
    C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subscheme.IdealSheafData :=
  C.ideal_sheaf_data_pullback_adapted_cover_pullback_factorization.comap C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι

theorem ideal_sheaf_data_on_subscheme_eq (C : adapted_cover_data p τ I c) :
    C.ideal_sheaf_data_on_subscheme = C.ideal_sheaf_data_pullback_adapted_cover_pullback_factorization.comap C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι := rfl

private theorem index_ideal_le_ker_comap (C : adapted_cover_data p τ I c) [IsClosedImmersion τ]
    (i : C.finite_open_cover_data_2.idx) :
    C.finite_open_cover_data_2.span_of_evaluated_polys i ≤ ideal_sheaf_data_restrict (Scheme.Hom.ker τ) (C.finite_open_cover_data_2.open_cover_sets i) := by
  rcases C.adapted i with ⟨htop, hnot⟩ | ⟨n, ch, S, j, hcard, h_mem_filter_5, existence_of_differentiable_determinant_function, hloc⟩
  · have h1 := ker_is_top_outside_image τ (C.finite_open_cover_data_2.open_cover_sets i) hnot
    rw [htop]
    exact h1.ge
  · rw [hloc, existence_of_differentiable_determinant_function]
    exact ch.chart_function_monotone_in_finset (Finset.singleton_subset_iff.mpr h_mem_filter_5)

private theorem subscheme_le_ker_comap (C : adapted_cover_data p τ I c) [IsClosedImmersion τ] :
    C.finite_open_cover_data_2.divisor_ideal_sheaf_data ≤ (Scheme.Hom.ker τ).comap C.finite_open_cover_data_2.divisor_structure_morphism := by
  refine divisor_cover_construction.finite_open_cover_data.ideal_sheaf_data_le_of_diagram C.finite_open_cover_data_2 ?_
  intro i
  rw [divisor_cover_construction.finite_open_cover_data.atlas_ideal_sheaf_comap_via_global,
    ← Scheme.IdealSheafData.comap_comp,
    divisor_cover_construction.finite_open_cover_data.atlas_chart_composite_factors_through_subscheme]
  exact index_ideal_le_ker_comap C i

theorem ideal_sheaf_data_recovery_from_subscheme (C : adapted_cover_data p τ I c)
    [IsClosedImmersion τ] :
    C.ideal_sheaf_data_pullback_adapted_cover_pullback_factorization = pushforward_ideal C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι C.ideal_sheaf_data_on_subscheme := by
  have hG : Scheme.Hom.ker C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι = C.finite_open_cover_data_2.divisor_ideal_sheaf_data := by
    simp
  have hle : Scheme.Hom.ker C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι ≤ C.ideal_sheaf_data_pullback_adapted_cover_pullback_factorization := by
    rw [hG, C.ideal_sheaf_data_pullback_eq_adapted_cover_pullback_factorization]
    exact le_trans (subscheme_le_ker_comap C)
      (Scheme.IdealSheafData.comap_mono C.proj (ker_le_map_ideal_sheaf τ I))
  have h2 := comap_map_ker_eq_of_closed_immersion C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι C.ideal_sheaf_data_pullback_adapted_cover_pullback_factorization hle
    C.ideal_sheaf_data_on_subscheme C.ideal_sheaf_data_on_subscheme_eq
  exact h2.symm

theorem subscheme_ideal_sheaf_data_via_factorization (C : adapted_cover_data p τ I c)
    [IsClosedImmersion τ] :
    C.ideal_sheaf_data_on_subscheme = pushforward_ideal C.closed_immersion_factorization_morphism (I.comap C.pullback_fst_x) := by
  have hqc : AlgebraicGeometry.QuasiCompact τ := inferInstance
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat C.proj :=
    divisor_cover_construction.finite_open_cover_data.diagram_morphism_is_flat C.finite_open_cover_data_2
  have h1 : (pushforward_ideal τ I).comap C.proj
      = pushforward_ideal C.pullback_snd_x (I.comap C.pullback_fst_x) :=
    ideal_map_comap_pullback_square C.is_pullback_square_adapted_cover_pullback_factorization I
  have h2 : pushforward_ideal C.pullback_snd_x (I.comap C.pullback_fst_x)
      = pushforward_ideal C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι
          (pushforward_ideal C.closed_immersion_factorization_morphism (I.comap C.pullback_fst_x)) := by
    have h := Scheme.IdealSheafData.map_comp (I.comap C.pullback_fst_x) C.closed_immersion_factorization_morphism
      C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι
    rw [C.closed_immersion_factorization_commutes] at h
    exact h
  have h3 : (pushforward_ideal C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι
        (pushforward_ideal C.closed_immersion_factorization_morphism (I.comap C.pullback_fst_x))).comap
        C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι
      = pushforward_ideal C.closed_immersion_factorization_morphism (I.comap C.pullback_fst_x) :=
    ideal_sheaf_data_map_comap_eq
      C.finite_open_cover_data_2.divisor_ideal_sheaf_data.subschemeι (pushforward_ideal C.closed_immersion_factorization_morphism (I.comap C.pullback_fst_x))
  rw [C.ideal_sheaf_data_on_subscheme_eq, C.ideal_sheaf_data_pullback_eq_adapted_cover_pullback_factorization, h1, h2, h3]

end adapted_cover_data

end ideal_sheaf_smooth_resolution

end
