import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.going_down_krull_dim
import Background.stalk_ideal_germ
import Background.smooth_invariant_properties
import Background.ideal_sheaf_pullback
import Background.irreducible_component_topology
import Background.irreducible_topology_properties
import Background.nash_blowing_up_generic
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.divisor_cover_construction
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.center_subscheme_telescope
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.noetherian_scheme_immersion

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_support_range {X : Scheme.{u}} (I : X.IdealSheafData) :
    Set.range ⇑I.subschemeι.base = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  rw [Scheme.IdealSheafData.range_subschemeι]

private theorem vanishing_ideal_support_in_closed {W : Scheme.{u}} (Z : TopologicalSpace.Closeds ↥W)
    (x : ↥W) (hx : x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support) : x ∈ (Z : Set ↥W) := by
  have h2 : x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).support :
      TopologicalSpace.Closeds ↥W) : Set ↥W) := hx
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  exact h2

private theorem reduced_closed_immersion_factors_through_vanishing_ideal {A W : Scheme.{u}} (f : A ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsReduced A]
    (K : TopologicalSpace.Closeds ↥W)
    (hK : (K : Set ↥W) = closure (Set.range ⇑f.base))
    (hle : Scheme.Hom.ker f ≤ Scheme.IdealSheafData.vanishingIdeal K) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ≅ A,
      e.hom ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
  have hrange : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base
      = (K : Set ↥W) := by
    rw [ideal_sheaf_support_range, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hle' : Scheme.Hom.ker f
      ≤ Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hle
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ⟶ A,
      ψ ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι :=
    ⟨IsClosedImmersion.lift f (Scheme.IdealSheafData.vanishingIdeal K).subschemeι hle',
      IsClosedImmersion.lift_fac _ _ hle'⟩
  have base_composition : ∀ x, f.base (ψ.base x)
      = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x := by
    intro x
    show (ψ ≫ f).base x = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x
    rw [hψ]
  have hinj : Function.Injective ⇑f.base := f.isEmbedding.injective
  have hsurj : Function.Surjective ⇑ψ.base := by
    intro a
    have h1 : f.base a ∈ (K : Set ↥W) := by
      rw [hK]
      exact subset_closure (Set.mem_range_self a)
    rw [← hrange] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, hinj (by rw [base_composition y]; exact hy)⟩
  have h_reduce : Set.range ⇑ψ.base = (Set.univ : Set ↥A) := hsurj.range_eq
  have : IsPreimmersion (ψ ≫ f) := by rw [hψ]; infer_instance
  have : IsPreimmersion ψ := IsPreimmersion.of_comp ψ f
  have : IsClosedImmersion ψ :=
    IsClosedImmersion.of_isPreimmersion ψ (by rw [h_reduce]; exact isClosed_univ)
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker ψ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, h_reduce, closure_univ]
    simp
  have : IsIso ψ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr existence_of_differentiable_determinant_function
  exact ⟨asIso ψ, hψ⟩

theorem reduced_closed_immersion_unique_iso {A B W : Scheme.{u}} (f : A ⟶ W) (g : B ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    [AlgebraicGeometry.IsReduced A] [AlgebraicGeometry.IsReduced B]
    (h : Set.range ⇑f.base = Set.range ⇑g.base) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have hA : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑f.base) :=
    Scheme.Hom.support_ker f
  have hB : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑g.base) := by
    rw [Scheme.Hom.support_ker f, h]
  have h_intersection_eq : (Scheme.Hom.ker g).support = (Scheme.Hom.ker f).support :=
    TopologicalSpace.Closeds.ext (by rw [Scheme.Hom.support_ker g, hB])
  obtain ⟨e₁, he₁⟩ := reduced_closed_immersion_factors_through_vanishing_ideal f (Scheme.Hom.ker f).support hA
    (by rw [Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  obtain ⟨e₂, he₂⟩ := reduced_closed_immersion_factors_through_vanishing_ideal g (Scheme.Hom.ker f).support hB
    (by rw [← h_intersection_eq, Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  have hcomp : (e₁.symm ≪≫ e₂).hom = e₁.inv ≫ e₂.hom := rfl
  rw [hcomp, Category.assoc, he₂, ← he₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem noetherian_stratification_pieces (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] :
    ∀ i ≤ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length,
      AlgebraicGeometry.IsNoetherian ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i) := by
  intro i hi
  have h := nash_blowing_up_data.noetherian_at_index
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient i hi
  rw [affine_embedding_data.convert_preserved_ambient_embedding_tower_2] at h
  exact h

private theorem ideal_sheaf_support_antitone {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (x : ↥X) (hx : x ∈ J.support) : x ∈ I.support :=
  (ideal_sheaf_vanishing_one_iff_support I x).mp
    (ideal_sheaf_vanishing_antitone_ideal h 1 ((ideal_sheaf_vanishing_one_iff_support J x).mpr hx))

private theorem ideal_sheaf_product_support {X : Scheme.{u}} (I J : X.IdealSheafData) (x : ↥X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  have h : (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
        ∪ ((J.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    simp
  constructor
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [h]
      exact hx
    exact h2

private theorem comap_support_iff {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) (x : ↥X) :
    x ∈ (I.comap f).support ↔ ⇑f.base x ∈ I.support := by
  constructor
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [comap_support_equals_preimage] at h
    exact h
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [comap_support_equals_preimage]
      exact hx
    exact h

private theorem irreducible_covered_by_finite_closed_union_ideal_sheaf_smooth_resolution_3 {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Set α} (hs : IsIrreducible s) (g : ι → Set α) :
    ∀ L : List ι, (∀ t ∈ L, IsClosed (g t)) → s ⊆ (⋃ t ∈ L, g t) → ∃ t ∈ L, s ⊆ g t := by
  intro L
  induction L with
  | nil =>
      intro _ hsub
      obtain ⟨x, hx⟩ := hs.nonempty
      obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.mp (hsub hx)
      simp at ht
  | cons a L ih =>
      intro nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hsub
      have h_support_subset : s ⊆ g a ∪ ⋃ t ∈ L, g t := by
        intro z hz
        obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp (hsub hz)
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hzt
        · exact Or.inr (Set.mem_biUnion ht' hzt)
      have image_subset_adjoin : IsClosed (g a) := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat a (List.mem_cons.mpr (Or.inl rfl))
      have u0_property : IsClosed (⋃ t ∈ L, g t) :=
        Set.Finite.isClosed_biUnion L.finite_toSet
          (fun t ht => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat t (List.mem_cons.mpr (Or.inr ht)))
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 _ _ image_subset_adjoin u0_property h_support_subset with h | h
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · obtain ⟨t, ht, height_one_spectrum_of_maximal⟩ := ih (fun t ht => nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat t (List.mem_cons.mpr (Or.inr ht))) h
        exact ⟨t, List.mem_cons.mpr (Or.inr ht), height_one_spectrum_of_maximal⟩

private theorem quasi_compact_preimage_ideal_data {X' X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace ↥X'] (π : X' ⟶ X) (Z J : X.IdealSheafData) :
    AlgebraicGeometry.QuasiCompact (ideal_sheaf_data_complement_support_morphism π Z J) := by
  have : AlgebraicGeometry.IsPreimmersion (ideal_sheaf_data_complement_support_morphism π Z J) := by
    rw [ideal_sheaf_data_complement_support_morphism_eq]
    infer_instance
  refine ⟨fun U _ _ => ?_⟩
  refine ((ideal_sheaf_data_complement_support_morphism π Z J).isEmbedding.isInducing.isCompact_iff).mpr ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _

private theorem support_membership_via_ideal_pullback {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z J : X.IdealSheafData)
    (hqc : AlgebraicGeometry.QuasiCompact (ideal_sheaf_data_complement_support_morphism π Z J)) (x : ↥X')
    (h1 : ⇑π.base x ∈ J.support) (h2 : ⇑π.base x ∉ Z.support) :
    x ∈ (ideal_sheaf_data_ker_of_morphism π Z J).support := by
  have := hqc
  have hxr : x ∈ Set.range ⇑(J.comap π).subschemeι.base := by
    rw [ideal_sheaf_support_range]
    exact (comap_support_iff π J x).mpr h1
  obtain ⟨y, hy⟩ := hxr
  have h3 : ⇑(J.comap π).subschemeι.base y ∉ (Z.comap π).support := by
    intro hc
    have h5 := (comap_support_iff π Z _).mp hc
    rw [hy] at h5
    exact h2 h5
  have hyo : y ∈ ideal_sheaf_data_complement_support π Z J := by
    rw [ideal_sheaf_data_complement_support_eq]
    have h4 : ⇑(J.comap π).subschemeι.base y
        ∉ ((((Z.comap π)).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := h3
    exact h4
  have hyr : y ∈ Set.range ⇑(ideal_sheaf_data_complement_support π Z J).ι.base := by
    have h_mul_le_left_2 : Set.range ⇑(ideal_sheaf_data_complement_support π Z J).ι.base
        = ((ideal_sheaf_data_complement_support π Z J : (J.comap π).subscheme.Opens) :
            Set ↥(J.comap π).subscheme) := (ideal_sheaf_data_complement_support π Z J).range_ι
    rw [h_mul_le_left_2]
    exact hyo
  obtain ⟨y', hy'⟩ := hyr
  have hcomp : ⇑(ideal_sheaf_data_complement_support_morphism π Z J).base y' = x := by
    rw [ideal_sheaf_data_complement_support_morphism_eq]
    show ⇑(J.comap π).subschemeι.base (⇑(ideal_sheaf_data_complement_support π Z J).ι.base y') = x
    rw [hy', hy]
  have hfin : x ∈ ((((ideal_sheaf_data_ker_of_morphism π Z J)).support : TopologicalSpace.Closeds ↥X')
      : Set ↥X') := by
    rw [ideal_sheaf_data_ker_of_morphism_eq, Scheme.Hom.support_ker]
    exact subset_closure ⟨y', hcomp⟩
  exact hfin

private def tower_ideal_sheaf {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (j : ℕ) :
    (S.step_three j).IdealSheafData :=
  S.ideal_sheaf_data_from_embedding.ideal j

private theorem tower_ideal_comap_recurrence {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (j : ℕ)
    (hj : j < S.edge_length) :
    ideal_sheaf_data_comap (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j) * tower_ideal_sheaf S (j + 1)
      = (tower_ideal_sheaf S j).comap (S.tower_map_nash_blowing_up_tower j) :=
  S.ideal_sheaf_data_from_embedding.tower_index_bound j hj

private theorem tower_ideal_le_next {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (j : ℕ)
    (hj : j < S.edge_length) : tower_ideal_sheaf S j ≤ S.center_ideal_data j :=
  (ideal_sheaf_le_iff _ _).mp (S.ideal_sheaf_data_from_embedding.ideal_sheaf_le_2 j hj)

private theorem tower_exceptional_list_recurrence {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (j : ℕ)
    (hj : j < S.edge_length) :
    S.boundary_data (j + 1)
      = List.map (ideal_sheaf_data_ker_of_morphism (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j)) (S.boundary_data j)
        ++ [ideal_sheaf_data_comap (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j)] :=
  S.ideal_sheaf_data_from_embedding.h_tower j hj

private theorem tower_base_range_iff_support {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (j : ℕ)
    (x : ↥(S.step_three j)) :
    x ∈ Set.range ⇑(S.tower_subscheme_inclusion j).base ↔ x ∈ (S.tower_ideal_seq j).support := by
  have h : Set.range ⇑(S.tower_subscheme_inclusion j).base
      = (((S.tower_ideal_seq j).support : TopologicalSpace.Closeds ↥(S.step_three j))
          : Set ↥(S.step_three j)) := by
    rw [S.subscheme_from_ideal_sheaf j]
    exact ideal_sheaf_support_range _
  constructor
  · intro hx
    have h2 : x ∈ Set.range ⇑(S.tower_subscheme_inclusion j).base := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((S.tower_ideal_seq j).support : TopologicalSpace.Closeds ↥(S.step_three j))
        : Set ↥(S.step_three j)) := hx
    rw [← h] at h2
    exact h2

private theorem tower_support_decomposition {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j))
    (hbase : ∀ x : ↥(S.step_three 0), x ∈ (tower_ideal_sheaf S 0).support →
      x ∈ Set.range ⇑(S.tower_subscheme_inclusion 0).base) :
    ∀ j ≤ S.edge_length, ∀ x : ↥(S.step_three j), x ∈ (tower_ideal_sheaf S j).support →
      x ∈ Set.range ⇑(S.tower_subscheme_inclusion j).base ∨ ∃ E ∈ S.boundary_data j, x ∈ E.support := by
  intro j
  induction j with
  | zero =>
      intro _ x hx
      exact Or.inl (hbase x hx)
  | succ j ih =>
      intro hj x hx
      have h_j_lt_w : j < S.edge_length := hj
      have h_family_bound : AlgebraicGeometry.IsNoetherian (S.step_three (j + 1)) := hN (j + 1) hj
      have noetherian_threshold : TopologicalSpace.NoetherianSpace ↥(S.step_three (j + 1)) := inferInstance
      have hxp : x ∈ (ideal_sheaf_data_comap (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j)
          * tower_ideal_sheaf S (j + 1)).support :=
        (ideal_sheaf_product_support (ideal_sheaf_data_comap (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j))
          (tower_ideal_sheaf S (j + 1)) x).mpr (Or.inr hx)
      rw [tower_ideal_comap_recurrence S j h_j_lt_w] at hxp
      have hx1 : ⇑(S.tower_map_nash_blowing_up_tower j).base x ∈ (tower_ideal_sheaf S j).support :=
        (comap_support_iff (S.tower_map_nash_blowing_up_tower j) (tower_ideal_sheaf S j) x).mp hxp
      by_cases h_extra_60 : x ∈ (ideal_sheaf_data_comap (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j)).support
      · have h_pair_in_s_2 : ideal_sheaf_data_comap (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j) ∈ S.boundary_data (j + 1) := by
          rw [tower_exceptional_list_recurrence S j h_j_lt_w]
          simp
        exact Or.inr ⟨_, h_pair_in_s_2, h_extra_60⟩
      · have hnc : ⇑(S.tower_map_nash_blowing_up_tower j).base x ∉ (S.center_ideal_data j).support := by
          intro hc
          apply h_extra_60
          have reduction_coordinate_height_dichotomy : x ∈ ((S.center_ideal_data j).comap (S.tower_map_nash_blowing_up_tower j)).support :=
            (comap_support_iff (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j) x).mpr hc
          rw [ideal_sheaf_data_comap_eq]
          exact reduction_coordinate_height_dichotomy
        rcases ih (le_of_lt h_j_lt_w) (⇑(S.tower_map_nash_blowing_up_tower j).base x) hx1 with hA | ⟨E, hE, hxE⟩
        · refine Or.inl ?_
          have h1 : ⇑(S.tower_map_nash_blowing_up_tower j).base x ∈ (S.tower_ideal_seq j).support :=
            (tower_base_range_iff_support S j _).mp hA
          have h2 := support_membership_via_ideal_pullback (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j)
            (S.tower_ideal_seq j)
            (quasi_compact_preimage_ideal_data (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j)
              (S.tower_ideal_seq j)) x h1 hnc
          refine (tower_base_range_iff_support S (j + 1) x).mpr ?_
          rw [S.successor_ideal_sheaf_recurrence j]
          exact h2
        · have h_pair_in_s_2 : ideal_sheaf_data_ker_of_morphism (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j) E
              ∈ S.boundary_data (j + 1) := by
            rw [tower_exceptional_list_recurrence S j h_j_lt_w]
            simp only [List.mem_append, List.mem_map]
            exact Or.inl ⟨E, hE, rfl⟩
          have pair_in_set := support_membership_via_ideal_pullback (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j) E
            (quasi_compact_preimage_ideal_data (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j) E) x hxE hnc
          exact Or.inr ⟨_, h_pair_in_s_2, pair_in_set⟩

private theorem tower_main_result {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j))
    (hsupp : ∀ j ≤ S.edge_length, ∀ x : ↥(S.step_three j), x ∈ (tower_ideal_sheaf S j).support →
      x ∈ Set.range ⇑(S.tower_subscheme_inclusion j).base ∨ ∃ E ∈ S.boundary_data j, x ∈ E.support)
    (main_conjunction_third_group_holds : ∀ j ≤ S.edge_length, ∀ C ∈ irreducibleComponents ↥(S.tower_subscheme j), ∀ E ∈ S.boundary_data j,
      ¬ (⇑(S.tower_subscheme_inclusion j).base '' C ⊆
        ((E.support : TopologicalSpace.Closeds ↥(S.step_three j)) : Set ↥(S.step_three j)))) :
    S.closed_subscheme_factorization := by
  intro i hi
  have h_norm_bound_9 : AlgebraicGeometry.IsNoetherian (S.step_three i) := hN i hi.le
  have h_noetherian_space_2 : TopologicalSpace.NoetherianSpace ↥(S.step_three i) := inferInstance
  have h_norm_convergence : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i) :=
    S.noetherian_space_transfer i h_noetherian_space_2
  have coeff_map_range_le : AlgebraicGeometry.Smooth
      ((S.center_ideal_data i).subschemeι ≫ S.stage_map_to_spec_k i) := S.ideal_sheaf_data_from_embedding.smooth_composite_at_index i hi
  have h_last_2 : AlgebraicGeometry.IsReduced (S.center_ideal_data i).subscheme :=
    smooth_over_field_implies_reduced_ideal_sheaf_smooth_resolution ((S.center_ideal_data i).subschemeι ≫ S.stage_map_to_spec_k i) coeff_map_range_le
  have h_cross_ratio : TopologicalSpace.NoetherianSpace ↥(S.center_ideal_data i).subscheme := inferInstance
  have range_eq_b : Set.range ⇑(S.tower_subscheme_inclusion i).base
      = (((S.tower_ideal_seq i).support : TopologicalSpace.Closeds ↥(S.step_three i))
          : Set ↥(S.step_three i)) := by
    rw [S.subscheme_from_ideal_sheaf i]
    exact ideal_sheaf_support_range _
  have range_c_nonempty : Set.range ⇑((S.center_ideal_data i).subschemeι).base
      = (((S.center_ideal_data i).support : TopologicalSpace.Closeds ↥(S.step_three i))
          : Set ↥(S.step_three i)) :=
    ideal_sheaf_support_range _
  have hdom : ∀ x : ↥(S.center_ideal_data i).subscheme,
      IsDomain (((S.center_ideal_data i).subscheme).presheaf.stalk x) := fun x =>
    smooth_over_field_implies_stalk_is_domain ((S.center_ideal_data i).subschemeι ≫ S.stage_map_to_spec_k i) coeff_map_range_le x
  have h_subset_range : ⇑(S.tower_subscheme_inclusion i).base '' S.union_of_family i
      ⊆ Set.range ⇑((S.center_ideal_data i).subschemeι).base := by
    rw [range_c_nonempty]
    exact S.image_in_support i
  have h_is_closed_10 : IsClosed (Set.range ⇑(S.tower_subscheme_inclusion i).base ∪
      ⋃ E ∈ S.boundary_data i,
        ((E.support : TopologicalSpace.Closeds ↥(S.step_three i)) : Set ↥(S.step_three i))) := by
    refine IsClosed.union ?_ ?_
    · rw [range_eq_b]
      exact ((S.tower_ideal_seq i).support).2
    · exact Set.Finite.isClosed_biUnion (S.boundary_data i).finite_toSet (fun E _ => (E.support).2)
  have hcomp : ∀ C ∈ S.good_irreducible_components_nash_blowing_up_tower i,
      ⇑((S.center_ideal_data i).subschemeι).base ⁻¹' (⇑(S.tower_subscheme_inclusion i).base '' C)
        ∈ irreducibleComponents ↥(S.center_ideal_data i).subscheme := by
    intro C hC
    obtain ⟨h_max_irred, h_c_subset_support⟩ := (S.good_irreducible_components_iff_nash_blowing_up_tower i C).mp hC
    have h_zero_locus_prop : IsIrreducible (⇑(S.tower_subscheme_inclusion i).base '' C) :=
      h_max_irred.1.image _ ((S.tower_subscheme_inclusion i).continuous).continuousOn
    have image_base_ring : ⇑(S.tower_subscheme_inclusion i).base '' C
        ⊆ Set.range ⇑((S.center_ideal_data i).subschemeι).base := by
      rw [range_c_nonempty]
      exact h_c_subset_support
    refine ⟨isEmbedding_preimage_irreducible
      ((S.center_ideal_data i).subschemeι.isEmbedding) h_zero_locus_prop image_base_ring, ?_⟩
    intro s hs hKs
    have h_card_image_le : ⇑((S.center_ideal_data i).subschemeι).base ''
        (⇑((S.center_ideal_data i).subschemeι).base ⁻¹' (⇑(S.tower_subscheme_inclusion i).base '' C))
        = ⇑(S.tower_subscheme_inclusion i).base '' C := Set.image_preimage_eq_of_subset image_base_ring
    have h_irreducible_ef : IsIrreducible (closure (⇑((S.center_ideal_data i).subschemeι).base '' s)) :=
      (hs.image _ (((S.center_ideal_data i).subschemeι).continuous).continuousOn).closure
    have image_subscheme : ⇑(S.tower_subscheme_inclusion i).base '' C
        ⊆ closure (⇑((S.center_ideal_data i).subschemeι).base '' s) := by
      rw [← h_card_image_le]
      exact (Set.image_mono hKs).trans subset_closure
    have image_base : ⇑((S.center_ideal_data i).subschemeι).base '' s
        ⊆ Set.range ⇑(S.tower_subscheme_inclusion i).base ∪
          ⋃ E ∈ S.boundary_data i,
            ((E.support : TopologicalSpace.Closeds ↥(S.step_three i)) : Set ↥(S.step_three i)) := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := hz
      have h1 : ⇑((S.center_ideal_data i).subschemeι).base w ∈ (S.center_ideal_data i).support := by
        have h0 : ⇑((S.center_ideal_data i).subschemeι).base w
            ∈ (((S.center_ideal_data i).support : TopologicalSpace.Closeds ↥(S.step_three i))
                : Set ↥(S.step_three i)) := by
          rw [← range_c_nonempty]
          exact Set.mem_range_self w
        exact h0
      have h2 : ⇑((S.center_ideal_data i).subschemeι).base w ∈ (tower_ideal_sheaf S i).support :=
        ideal_sheaf_support_antitone (tower_ideal_le_next S i hi) _ h1
      rcases hsupp i hi.le _ h2 with hA | ⟨E, hE, hxE⟩
      · exact Or.inl hA
      · exact Or.inr (Set.mem_biUnion hE hxE)
    have closure_image_x : closure (⇑((S.center_ideal_data i).subschemeι).base '' s)
        ⊆ Set.range ⇑(S.tower_subscheme_inclusion i).base ∪
          ⋃ E ∈ S.boundary_data i,
            ((E.support : TopologicalSpace.Closeds ↥(S.step_three i)) : Set ↥(S.step_three i)) :=
      (IsClosed.closure_subset_iff h_is_closed_10).mpr image_base
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp h_irreducible_ef.2 _ _
        (by rw [range_eq_b]; exact ((S.tower_ideal_seq i).support).2)
        (Set.Finite.isClosed_biUnion (S.boundary_data i).finite_toSet (fun E _ => (E.support).2))
        closure_image_x with p_j_eq_two_false | p_j_eq_two_false
    · have hG := h_max_irred.2
        (isEmbedding_preimage_irreducible ((S.tower_subscheme_inclusion i).isEmbedding) h_irreducible_ef p_j_eq_two_false)
        (fun z hz => image_subscheme (Set.mem_image_of_mem _ hz))
      have h_total_deg_zero : closure (⇑((S.center_ideal_data i).subschemeι).base '' s)
          ⊆ ⇑(S.tower_subscheme_inclusion i).base '' C := by
        rw [← Set.image_preimage_eq_of_subset p_j_eq_two_false]
        exact Set.image_mono hG
      intro z hz
      exact h_total_deg_zero (subset_closure (Set.mem_image_of_mem _ hz))
    · obtain ⟨E, hE, hFE⟩ := irreducible_covered_by_finite_closed_union_ideal_sheaf_smooth_resolution_3 h_irreducible_ef
        (fun E : (S.step_three i).IdealSheafData =>
          ((E.support : TopologicalSpace.Closeds ↥(S.step_three i)) : Set ↥(S.step_three i)))
        (S.boundary_data i) (fun E _ => (E.support).2) p_j_eq_two_false
      exact ((main_conjunction_third_group_holds i hi.le C h_max_irred E hE) (image_subscheme.trans hFE)).elim
  have h_preimage_mem_2 : ⇑((S.center_ideal_data i).subschemeι).base ⁻¹'
      (⇑(S.tower_subscheme_inclusion i).base '' S.union_of_family i)
      = ⋃₀ ((fun C : Set ↥(S.tower_subscheme i) =>
          ⇑((S.center_ideal_data i).subschemeι).base ⁻¹' (⇑(S.tower_subscheme_inclusion i).base '' C))
            '' S.good_irreducible_components_nash_blowing_up_tower i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [S.union_of_family_eq i] at hw
      obtain ⟨C, hC, h_cont_diff_11⟩ := hw
      exact ⟨_, ⟨C, hC, rfl⟩, ⟨w, h_cont_diff_11, hwz⟩⟩
    · intro hz
      obtain ⟨t, ⟨C, hC, rfl⟩, hzt⟩ := hz
      obtain ⟨w, h_cont_diff_11, hwz⟩ := hzt
      refine ⟨w, ?_, hwz⟩
      rw [S.union_of_family_eq i]
      exact ⟨C, hC, h_cont_diff_11⟩
  have center_ideal_open : IsOpen (⇑((S.center_ideal_data i).subschemeι).base ⁻¹'
      (⇑(S.tower_subscheme_inclusion i).base '' S.union_of_family i)) := by
    rw [h_preimage_mem_2]
    refine noetherian_union_open_if_disjoint_from_components _ ?_
    · intro definable_by_bounded_degree_polynomials h_coeff_bounded_3 W hW h_definable
      obtain ⟨C, hC, rfl⟩ := h_coeff_bounded_3
      rw [Set.disjoint_left]
      intro z coordinate_satisfies_H hz2
      have h_irred_meet := irreducible_components_meet_is_equal _ hdom (hcomp C hC) hW coordinate_satisfies_H hz2
      refine h_definable ?_
      rw [← h_irred_meet]
      exact ⟨C, hC, rfl⟩
  have h_closed_embedding_2 : Topology.IsClosedEmbedding ⇑(S.tower_subscheme_inclusion i).base := by
    refine ⟨(S.tower_subscheme_inclusion i).isEmbedding, ?_⟩
    rw [range_eq_b]
    exact ((S.tower_ideal_seq i).support).2
  have is_closed_set : IsClosed (⇑((S.center_ideal_data i).subschemeι).base ⁻¹'
      (⇑(S.tower_subscheme_inclusion i).base '' S.union_of_family i)) :=
    (h_closed_embedding_2.isClosedMap _ (S.union_is_closed i)).preimage
      ((S.center_ideal_data i).subschemeι).continuous
  obtain ⟨U, h_complement_open⟩ : ∃ U : ((S.center_ideal_data i).subscheme).Opens,
      (U : Set ↥(S.center_ideal_data i).subscheme)
        = ⇑((S.center_ideal_data i).subschemeι).base ⁻¹'
          (⇑(S.tower_subscheme_inclusion i).base '' S.union_of_family i) :=
    ⟨⟨_, center_ideal_open⟩, rfl⟩
  have u0_property : IsClosed ((U : Set ↥(S.center_ideal_data i).subscheme)) := by
    rw [h_complement_open]
    exact is_closed_set
  have : AlgebraicGeometry.IsClosedImmersion U.ι :=
    Scheme.Opens.closed_open_is_closed_immersion U u0_property
  have : AlgebraicGeometry.IsReduced (S.vanishing_ideal_data i).subscheme := by
    rw [S.vanishing_ideal_eq i]
    exact Scheme.IdealSheafData.vanishingIdeal_subscheme_isReduced _ _
  have range_eq_union : Set.range ⇑(S.vanishing_subscheme_inclusion_nash_blowing_up_tower i).base = S.union_of_family i := by
    have h1 : Set.range ⇑(S.vanishing_subscheme_inclusion_nash_blowing_up_tower i).base
        = (((S.vanishing_ideal_data i).support : TopologicalSpace.Closeds ↥(S.tower_subscheme i))
            : Set ↥(S.tower_subscheme i)) := ideal_sheaf_support_range _
    rw [h1, S.vanishing_ideal_eq i, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      S.closure_equals_union i]
  have hrf : Set.range ⇑(S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i).base
      = ⇑(S.tower_subscheme_inclusion i).base '' S.union_of_family i := by
    rw [Scheme.Hom.range_comp_base, range_eq_union]
  have ball_subset_x : Set.range ⇑U.ι.base = (U : Set ↥(S.center_ideal_data i).subscheme) := U.range_ι
  have place_log_norm_eq : Set.range ⇑(U.ι ≫ (S.center_ideal_data i).subschemeι).base
      = ⇑(S.tower_subscheme_inclusion i).base '' S.union_of_family i := by
    rw [Scheme.Hom.range_comp_base, ball_subset_x, h_complement_open]
    exact Set.image_preimage_eq_of_subset h_subset_range
  obtain ⟨e, he⟩ := reduced_closed_immersion_unique_iso (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i)
    (U.ι ≫ (S.center_ideal_data i).subschemeι) (hrf.trans place_log_norm_eq.symm)
  exact ⟨U, u0_property, e, he⟩

private theorem tower_produces_result (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] :
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).closed_subscheme_factorization := by
  have hN := noetherian_stratification_pieces A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma
  have h_sigma_on_closure :
      IsClosed (Set.range ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion 0).base) := by
    rw [(affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).subscheme_from_ideal_sheaf 0, ideal_sheaf_support_range]
    exact (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_ideal_seq 0).support).2
  have heq : tower_ideal_sheaf (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) 0
      = Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion 0).base, h_sigma_on_closure⟩ :
          TopologicalSpace.Closeds ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three 0)) :=
    open_immersion_smooth_transfer.ideal_zero_is_vanishing_of_closed_range
      (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) A h_sigma_on_closure
  have hbase : ∀ x : ↥((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three 0),
      x ∈ (tower_ideal_sheaf (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) 0).support →
        x ∈ Set.range ⇑((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_subscheme_inclusion 0).base := by
    intro x hx
    rw [heq] at hx
    exact vanishing_ideal_support_in_closed _ x hx
  refine tower_main_result _ hN (tower_support_decomposition _ hN hbase) ?_
  intro j hj C hC E hE
  exact open_immersion_smooth_transfer.component_not_contained_in_boundary_support
    (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) A j hj C hC E hE

theorem main_construction_exists_ideal_sheaf_smooth_resolution (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    property_holds_ideal_sheaf_smooth_resolution_3 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _ i hi
  obtain ⟨T, h_irred_component_closed, e, he⟩ := tower_produces_result A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma i hi
  have congr_stratum_incl : AlgebraicGeometry.Smooth
      (((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).center_ideal_data i).subschemeι
        ≫ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).stage_map_to_spec_k i) :=
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).ideal_sheaf_data_from_embedding.smooth_composite_at_index i hi
  have : AlgebraicGeometry.IsClosedImmersion T.ι :=
    Scheme.Opens.closed_open_is_closed_immersion T h_irred_component_closed
  have key := congrArg
    (fun m => m ≫ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).stage_map_to_spec_k i) he
  simp only [Category.assoc] at key
  rw [← key]
  infer_instance

theorem main_property_holds_ideal_sheaf_smooth_resolution (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    property_holds_ideal_sheaf_smooth_resolution_6 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  exact tower_produces_result A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma

end ideal_sheaf_smooth_resolution

end
