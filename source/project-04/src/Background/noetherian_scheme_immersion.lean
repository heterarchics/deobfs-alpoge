import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.locally_principal_ideal_sheaf
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.smooth_invariant_properties
import Background.closed_open_subscheme_complement
import Background.coproduct_injection_topology
import Background.kernel_subscheme_reduced
import Background.ideal_sheaf_construction
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem noetherian_closed_immersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact (Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing.noetherianSpace

private theorem noetherian_open_immersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact f.isOpenEmbedding.toIsEmbedding.toIsInducing.noetherianSpace

private theorem range_comp_base {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext x
  simp [Set.range_comp]

private theorem quasi_compact_ideal_sheaf_subscheme {X X₁ : Scheme.{u}}
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (h : TopologicalSpace.NoetherianSpace ↥X₁) :
    AlgebraicGeometry.QuasiCompact (complement_support_inclusion_morphism π Z D) := by
  have := noetherian_open_immersion (Scheme.Opens.ι (complement_support_open_in_subscheme π Z D))
    (noetherian_closed_immersion (D.comap π).subschemeι h)
  infer_instance

private theorem ker_eq_under_iso {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (e : A ≅ B) (h : e.hom ≫ g = f) : Scheme.Hom.ker f = Scheme.Hom.ker g := by
  have : CategoryTheory.IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact ker_eq_of_iso_factor f g e.hom h

private theorem ker_comap_open_restriction {A X : Scheme.{u}} (a : A ⟶ X)
    (U : X.Opens) (V : A.Opens)
    (hle : ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) ⊆ ((V : A.Opens) : Set ↥A))
    [AlgebraicGeometry.QuasiCompact a]
    [AlgebraicGeometry.QuasiCompact (Scheme.Opens.ι V ≫ a)] :
    (Scheme.Hom.ker (Scheme.Opens.ι V ≫ a)).comap (Scheme.Opens.ι U)
      = (Scheme.Hom.ker a).comap (Scheme.Opens.ι U) := by
  have h_preimage_open_2 : ((Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U) : (V.toScheme).Opens) :
        Set ↥(V.toScheme))
      = ⇑(Scheme.Opens.ι V).base ⁻¹' ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) := rfl
  have h_range_eq_coe : Set.range ⇑(Scheme.Opens.ι V).base = ((V : A.Opens) : Set ↥A) :=
    Scheme.Opens.range_ι V
  have hrange : Set.range
        ⇑(Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V).base
      = Set.range ⇑(Scheme.Opens.ι (a ⁻¹ᵁ U)).base := by
    rw [range_comp_base, Scheme.Opens.range_ι, Scheme.Opens.range_ι, h_preimage_open_2,
      Set.image_preimage_eq_inter_range, h_range_eq_coe, Set.inter_eq_self_of_subset_left hle]
  have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
      (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
      (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange
  have h1 : ((Scheme.Opens.ι V ≫ a) ∣_ U) ≫ Scheme.Opens.ι U
      = Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ (Scheme.Opens.ι V ≫ a) :=
    morphismRestrict_ι (Scheme.Opens.ι V ≫ a) U
  have hcomm : (IsOpenImmersion.isoOfRangeEq
        (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
        (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange).hom ≫ (a ∣_ U)
      = (Scheme.Opens.ι V ≫ a) ∣_ U := by
    refine (cancel_mono (Scheme.Opens.ι U)).mp ?_
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hfac]
    exact (Category.assoc _ _ _).trans h1.symm
  rw [hom_ker_comap_eq_restriction_ker (Scheme.Opens.ι V ≫ a) U,
    hom_ker_comap_eq_restriction_ker a U]
  exact ker_eq_under_iso _ _ _ hcomm

private theorem subscheme_iso_transport {X : Scheme.{u}} {J J' : X.IdealSheafData} (h : J = J')
    {T : Scheme.{u}} (f : T ⟶ X)
    (he : ∃ e : J'.subscheme ≅ T, e.hom ≫ f = J'.subschemeι) :
    ∃ e : J.subscheme ≅ T, e.hom ≫ f = J.subschemeι := by
  subst h
  exact he

private theorem irreducible_component_open_embedding {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → B) (hf : Topology.IsOpenEmbedding f)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (Set.range f)) {T : Set A} (hT : T ∈ irreducibleComponents A) :
    f '' T ∈ irreducibleComponents B := by
  have h_irred_component_2 : IsIrreducible T := hT.1
  have hmax : ∀ ⦃D : Set B⦄, IsIrreducible D → f '' T ≤ D → D ≤ f '' T := by
    intro D hD supp_triangular_subset
    have norm_quotient_ge_one : D ⊆ Set.range f := by
      by_contra hcon
      obtain ⟨z, h_fixed_point_2, hz⟩ := Set.not_subset.mp hcon
      obtain ⟨a0, ha0⟩ := h_irred_component_2.1
      have hw : (D ∩ Set.range f).Nonempty := ⟨f a0, supp_triangular_subset ⟨a0, ha0, rfl⟩, ⟨a0, rfl⟩⟩
      obtain ⟨y, -, hy1, hy2⟩ :=
        hD.2 (Set.range f) (Set.range f)ᶜ hf.isOpen_range nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.isOpen_compl hw ⟨z, h_fixed_point_2, hz⟩
      exact hy2 hy1
    have hpre : IsIrreducible (f ⁻¹' D) := by
      constructor
      · obtain ⟨b, hb⟩ := hD.1
        obtain ⟨a, rfl⟩ := norm_quotient_ge_one hb
        exact ⟨a, hb⟩
      · intro O₁ O₂ h_gaussian_2 h_open_embedding h₁ h₂
        obtain ⟨x₁, h_x_one, h_second_component_13⟩ := h₁
        obtain ⟨x₂, hx2_prop, h_witness_59⟩ := h₂
        obtain ⟨y, h_approx_growth, hy1, hy2⟩ :=
          hD.2 (f '' O₁) (f '' O₂) (hf.isOpenMap _ h_gaussian_2) (hf.isOpenMap _ h_open_embedding)
            ⟨f x₁, h_x_one, ⟨x₁, h_second_component_13, rfl⟩⟩ ⟨f x₂, hx2_prop, ⟨x₂, h_witness_59, rfl⟩⟩
        obtain ⟨a₁, ha₁, h_a_one⟩ := hy1
        obtain ⟨a₂, ha₂, h_y2_eq⟩ := hy2
        refine ⟨a₂, ?_, ?_, ha₂⟩
        · show f a₂ ∈ D
          rw [h_y2_eq]
          exact h_approx_growth
        · have q_exists : a₂ = a₁ := hf.injective (h_y2_eq.trans h_a_one.symm)
          rw [q_exists]
          exact ha₁
    have h_t_upper_bound : T ≤ f ⁻¹' D := fun x hx => supp_triangular_subset ⟨x, hx, rfl⟩
    intro y hy
    obtain ⟨a, rfl⟩ := norm_quotient_ge_one hy
    exact ⟨a, hT.2 hpre h_t_upper_bound hy, rfl⟩
  exact ⟨h_irred_component_2.image f hf.continuous.continuousOn, hmax⟩

private def coprod_assoc_left (A F G : Scheme.{u}) : (A ⨿ (F ⨿ G)) ⟶ ((A ⨿ G) ⨿ F) :=
  coprod.desc (coprod.inl ≫ coprod.inl) (coprod.desc coprod.inr (coprod.inr ≫ coprod.inl))

private def coprod_assoc_right (A F G : Scheme.{u}) : ((A ⨿ G) ⨿ F) ⟶ (A ⨿ (F ⨿ G)) :=
  coprod.desc (coprod.desc coprod.inl (coprod.inr ≫ coprod.inr)) (coprod.inl ≫ coprod.inr)

private theorem coprod_assoc_is_iso (A F G : Scheme.{u}) :
    CategoryTheory.IsIso (coprod_assoc_left A F G) := by
  refine ⟨⟨coprod_assoc_right A F G, ?_, ?_⟩⟩
  · refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [coprod_assoc_left, coprod_assoc_right, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
  · refine coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_ <;>
      simp only [coprod_assoc_left, coprod_assoc_right, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]

private theorem coprod_desc_factorization_criterion {A B F G : Scheme.{u}} (a : A ⟶ B) (g : G ⟶ B)
    (K : B.IdealSheafData) (J : (B ⨿ F).IdealSheafData)
    (hinl : J.comap (coprod.inl : B ⟶ B ⨿ F) = K)
    (hinr : J.comap (coprod.inr : F ⟶ B ⨿ F) = ⊤)
    (h : normalized_blowup (coprod.desc a g) K) :
    normalized_blowup (coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
      (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F)))) J := by
  have height_invariance_under_field_embedding : normalized_blowup (coprod.map (coprod.desc a g) (𝟙 F)) J := by
    refine normalized_blowup.ideal_sheaf_coprod_decomposition ?_ ?_
    · rw [hinl]
      exact h
    · rw [hinr]
      exact identity_preserves_top_ideal _
  have := coprod_assoc_is_iso A F G
  have hfac : coprod_assoc_left A F G ≫ coprod.map (coprod.desc a g) (𝟙 F)
      = coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
        (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F))) := by
    refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [coprod_assoc_left, Category.assoc, coprod.inl_desc, coprod.inr_desc,
        coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
        Category.id_comp]
  exact iso_transfer _ _ (coprod_assoc_left A F G) hfac _ height_invariance_under_field_embedding

namespace affine_embedding_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)

theorem successor_ideal_sheaf_recurrence (i : ℕ) :
    S.tower_ideal_seq (i + 1) =
      ideal_sheaf_data_ker_of_morphism (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i) (S.tower_ideal_seq i) :=
  S.tower_ideal_seq_succ i

theorem subscheme_from_ideal_sheaf (j : ℕ) : S.tower_subscheme_inclusion j = (S.tower_ideal_seq j).subschemeι := rfl

theorem noetherian_space_transfer (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.step_three j)) :
    TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme j) :=
  noetherian_closed_immersion (S.tower_subscheme_inclusion j) h

def open_set_as_opens (i : ℕ) (h : IsOpen (S.union_of_family i)) : (S.tower_subscheme i).Opens :=
  ⟨S.union_of_family i, h⟩

theorem open_set_coercion_eq (i : ℕ) (h : IsOpen (S.union_of_family i)) :
    ((S.open_set_as_opens i h : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) =
      S.union_of_family i := rfl

theorem membership_in_open_set_opens (i : ℕ) (h : IsOpen (S.union_of_family i)) (x : ↥(S.tower_subscheme i)) :
    x ∈ S.open_set_as_opens i h ↔ x ∈ S.union_of_family i := Iff.rfl

theorem image_in_support (i : ℕ) :
    ⇑(S.tower_subscheme_inclusion i).base '' (S.union_of_family i) ⊆
      ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
  exact ((S.good_irreducible_components_iff_nash_blowing_up_tower i C).mp hC).2 (Set.mem_image_of_mem _ hxC)

theorem range_subset_of_opens (i : ℕ) (_hi : i < S.edge_length)
    (hN : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i))
    (hN' : TopologicalSpace.NoetherianSpace ↥(S.step_three (i + 1)))
    (hopen : IsOpen (S.union_of_family i)) :
    Set.range ⇑(S.subscheme_lift i).base ⊆
      ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
  have := hN
  have hqc : AlgebraicGeometry.QuasiCompact
      (complement_support_inclusion_morphism (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i) (S.tower_ideal_seq i)) :=
    quasi_compact_ideal_sheaf_subscheme _ _ _ hN'
  have is_closed_embedding : Topology.IsClosedEmbedding ⇑(S.tower_subscheme_inclusion i).base :=
    Scheme.Hom.isClosedEmbedding (S.tower_subscheme_inclusion i)
  have h_complement_open : ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))
      = (S.union_of_family i)ᶜ := by
    rw [S.complement_open_eq i, S.closure_equals_union i]
  have is_closed_set_3 : IsClosed (⇑(S.tower_subscheme_inclusion i).base ''
      ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))) := by
    refine is_closed_embedding.isClosedMap _ ?_
    rw [h_complement_open]
    exact hopen.isClosed_compl
  have hsub : (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
        ((S.center_ideal_data i).support : Set ↥(S.step_three i)))
      ⊆ ⇑(S.tower_subscheme_inclusion i).base ''
        ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
    rintro w ⟨hw, hw'⟩
    have exists_lift_with_decomposition : w ∈ Set.range ⇑(S.tower_subscheme_inclusion i).base := by
      rw [Scheme.IdealSheafData.range_subschemeι (S.tower_ideal_seq i)]
      exact hw
    obtain ⟨z, rfl⟩ := exists_lift_with_decomposition
    refine ⟨z, ?_, rfl⟩
    rw [h_complement_open]
    intro hz
    exact hw' (S.image_in_support i ⟨z, hz, rfl⟩)
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : closure (⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
        (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
          ((S.center_ideal_data i).support : Set ↥(S.step_three i))))
      ⊆ ⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹' (⇑(S.tower_subscheme_inclusion i).base ''
        ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))) :=
    closure_minimal (Set.preimage_mono hsub)
      (is_closed_set_3.preimage (S.tower_map_nash_blowing_up_tower i).base.hom.continuous)
  rintro _ ⟨x, rfl⟩
  have h1 : ⇑(S.tower_subscheme_inclusion (i + 1)).base x ∈
      ((S.tower_ideal_seq (i + 1)).support : Set ↥(S.step_three (i + 1))) := by
    rw [← Scheme.IdealSheafData.range_subschemeι (S.tower_ideal_seq (i + 1))]
    exact Set.mem_range_self x
  rw [S.tower_ideal_seq_succ i, ideal_sheaf_map_support_eq_closure] at h1
  have h2 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h1
  have he : ⇑(S.tower_subscheme_inclusion i).base (⇑(S.subscheme_lift i).base x)
      = ⇑(S.tower_map_nash_blowing_up_tower i).base (⇑(S.tower_subscheme_inclusion (i + 1)).base x) := by
    have h := congrArg (fun m : S.tower_subscheme (i + 1) ⟶ S.step_three i => ⇑m.base x) (S.subscheme_lift_commutes i)
    simpa using h
  have h3 : ⇑(S.tower_subscheme_inclusion i).base (⇑(S.subscheme_lift i).base x) ∈
      ⇑(S.tower_subscheme_inclusion i).base ''
        ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
    rw [he]
    exact h2
  obtain ⟨z, hz, hzeq⟩ := h3
  have z_decomposition : z = ⇑(S.subscheme_lift i).base x := is_closed_embedding.injective hzeq
  rw [← z_decomposition]
  exact hz

theorem reduced_open_isomorphism_exists (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.tower_subscheme i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i))
    (hopen : IsOpen (S.union_of_family i)) :
    ∃ e : S.vanishing_subscheme_nash_blowing_up_tower i ≅ Scheme.Opens.toScheme (S.open_set_as_opens i hopen),
      e.hom ≫ Scheme.Opens.ι (S.open_set_as_opens i hopen) = S.vanishing_subscheme_inclusion_nash_blowing_up_tower i := by
  have := hN
  have hC : IsClosed ((S.open_set_as_opens i hopen : (S.tower_subscheme i).Opens) :
      Set ↥(S.tower_subscheme i)) := S.union_is_closed i
  have eq_maximal_ideal : S.vanishing_ideal_data i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.open_set_as_opens i hopen : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)), hC⟩ :
            TopologicalSpace.Closeds ↥(S.tower_subscheme i)) := by
    rw [S.vanishing_ideal_eq i]
    congr 1
    exact TopologicalSpace.Closeds.ext (S.closure_equals_union i)
  exact subscheme_iso_transport eq_maximal_ideal _
    (closed_open_iso_vanishing_ideal_subscheme (S.open_set_as_opens i hopen) hC)

private theorem coprod_desc_satisfies_lift_property (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.tower_subscheme i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i))
    (hopen : IsOpen (S.union_of_family i))
    (hf : Set.range ⇑(S.subscheme_lift i).base ⊆ Set.range ⇑(S.complement_open_set i).ι.base)
    (v_le_bound_expr : normalized_blowup (IsOpenImmersion.lift (S.complement_open_set i).ι (S.subscheme_lift i) hf)
      ((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι)) :
    normalized_blowup (coprod.desc (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i)) (S.kernel_ideal_sheaf i) := by
  have := hN
  have h_complement_open : ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))
      = (S.union_of_family i)ᶜ := by
    rw [S.complement_open_eq i, S.closure_equals_union i]
  have h_open_set : ((S.open_set_as_opens i hopen : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))
      = S.union_of_family i := rfl
  have hcompl : IsCompl (S.complement_open_set i) (S.open_set_as_opens i hopen) := by
    constructor
    · rw [disjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_inf, h_complement_open, h_open_set, TopologicalSpace.Opens.coe_bot]
      exact Set.compl_inter_self _
    · rw [codisjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_sup, h_complement_open, h_open_set, TopologicalSpace.Opens.coe_top]
      exact Set.compl_union_self _
  obtain ⟨e', coroot_commutes_with_other_e⟩ := S.reduced_open_isomorphism_exists i hN hopen
  have hg : Set.range ⇑(S.vanishing_subscheme_inclusion_nash_blowing_up_tower i).base ⊆ Set.range ⇑(S.open_set_as_opens i hopen).ι.base := by
    rw [← coroot_commutes_with_other_e]
    rintro _ ⟨z, rfl⟩
    exact ⟨⇑e'.hom.base z, by simp⟩
  have h_lift_eq_e_hom : IsOpenImmersion.lift (S.open_set_as_opens i hopen).ι (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i) hg = e'.hom := by
    refine (cancel_mono (S.open_set_as_opens i hopen).ι).mp ?_
    rw [IsOpenImmersion.lift_fac, coroot_commutes_with_other_e]
  have : CategoryTheory.IsIso
      (IsOpenImmersion.lift (S.open_set_as_opens i hopen).ι (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i) hg) := by
    rw [h_lift_eq_e_hom]
    infer_instance
  have h_param_bound_4 : TopologicalSpace.NoetherianSpace ↥((S.complement_open_set i).toScheme) :=
    noetherian_open_immersion (S.complement_open_set i).ι hN
  have h_support_cast : TopologicalSpace.NoetherianSpace
      ↥(((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subscheme) :=
    noetherian_closed_immersion
      ((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι h_param_bound_4
  have integral_valued_implies_bounded_denominator : AlgebraicGeometry.QuasiCompact
      ((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι := inferInstance
  have norm_inv_two_rat_le_one : AlgebraicGeometry.QuasiCompact
      (((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι ≫
        (S.complement_open_set i).ι) := inferInstance
  have h_encard_le : (S.kernel_ideal_sheaf i).comap (S.complement_open_set i).ι
      = (S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι := by
    rw [S.kernel_ideal_sheaf_eq i]
    exact ker_comap_subscheme_open_immersion _ _
  have j_le_vj : (S.kernel_ideal_sheaf i).comap (S.open_set_as_opens i hopen).ι = ⊤ := by
    rw [S.kernel_ideal_sheaf_eq i]
    refine comap_top_of_disjoint_support _ _ ?_
    intro x hx
    have hx' : ⇑(S.open_set_as_opens i hopen).ι.base x ∈
        ((Scheme.Hom.ker (((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι ≫
          (S.complement_open_set i).ι)).support : Set ↥(S.tower_subscheme i)) := hx
    rw [Scheme.Hom.support_ker (((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι ≫
      (S.complement_open_set i).ι)] at hx'
    have term_shfzrx : Set.range ⇑((((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι ≫
        (S.complement_open_set i).ι)).base
        ⊆ ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
      rw [← Scheme.Opens.range_ι (S.complement_open_set i)]
      rintro _ ⟨z, rfl⟩
      exact ⟨⇑(((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι).base z, by simp⟩
    have is_closed_set : IsClosed
        ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
      rw [h_complement_open]
      exact hopen.isClosed_compl
    have hmem := closure_minimal term_shfzrx is_closed_set hx'
    rw [h_complement_open] at hmem
    refine hmem ?_
    have h0 : ⇑(S.open_set_as_opens i hopen).ι.base x ∈
        Set.range ⇑(S.open_set_as_opens i hopen).ι.base := Set.mem_range_self x
    rw [Scheme.Opens.range_ι] at h0
    exact h0
  have open_immersion_iso : ∀ b : Bool, AlgebraicGeometry.IsOpenImmersion
      (Bool.rec (motive := fun b : Bool =>
          (cond b (S.complement_open_set i).toScheme (S.open_set_as_opens i hopen).toScheme) ⟶ S.tower_subscheme i)
        (S.open_set_as_opens i hopen).ι (S.complement_open_set i).ι b) := by
    intro b
    cases b
    · exact inferInstanceAs
        (AlgebraicGeometry.IsOpenImmersion (S.open_set_as_opens i hopen).ι)
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (S.complement_open_set i).ι)
  refine normalized_blowup.normalized_blowup_local_check _ _
    (fun b : Bool => cond b (S.complement_open_set i).toScheme (S.open_set_as_opens i hopen).toScheme)
    (Bool.rec (motive := fun b : Bool =>
        (cond b (S.complement_open_set i).toScheme (S.open_set_as_opens i hopen).toScheme) ⟶ S.tower_subscheme i)
      (S.open_set_as_opens i hopen).ι (S.complement_open_set i).ι) ?_ ?_
  · intro x
    by_cases hx : x ∈ S.union_of_family i
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑(S.open_set_as_opens i hopen).ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑(S.complement_open_set i).ι.base
      rw [Scheme.Opens.range_ι, h_complement_open]
      exact hx
  · intro b
    cases b
    · show normalized_blowup (pullback.snd (coprod.desc (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i))
        (S.open_set_as_opens i hopen).ι) ((S.kernel_ideal_sheaf i).comap (S.open_set_as_opens i hopen).ι)
      rw [j_le_vj]
      obtain ⟨e, he1, _⟩ :=
        pullback_coproduct_V_is_iso_to_F (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i) hcompl hf hg
      have : CategoryTheory.IsIso (pullback.snd (coprod.desc (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i))
          (S.open_set_as_opens i hopen).ι) := by
        rw [← he1]
        infer_instance
      exact normalized_blowup.iso_preserves_top_ideal _
    · show normalized_blowup (pullback.snd (coprod.desc (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i))
        (S.complement_open_set i).ι) ((S.kernel_ideal_sheaf i).comap (S.complement_open_set i).ι)
      rw [h_encard_le]
      obtain ⟨e, he1, _⟩ :=
        pullback_coproduct_U_is_iso_to_A (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i) hcompl hf hg
      exact iso_transfer _ _ e.hom he1 _ v_le_bound_expr

theorem reduced_at_each_stage [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j, j ≤ S.edge_length → AlgebraicGeometry.IsNoetherian (S.step_three j))
    (j : ℕ) (hj : j ≤ S.edge_length) :
    AlgebraicGeometry.IsReduced (S.tower_subscheme j) := by
  revert hj
  induction j with
  | zero =>
    intro _
    have := S.is_closed_immersion_5
    have hq : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.chain_from_embedding.isoZero.inv) := inferInstance
    exact kernel_subscheme_is_reduced (S.emb ≫ S.chain_from_embedding.isoZero.inv)
  | succ n ih =>
    intro hj
    have hn : n < S.edge_length := Nat.lt_of_succ_le hj
    have : AlgebraicGeometry.IsReduced (S.tower_ideal_seq n).subscheme := ih (le_of_lt hn)
    have h_integrality_3 : TopologicalSpace.NoetherianSpace ↥(S.step_three (n + 1)) := by
      have : AlgebraicGeometry.IsNoetherian (S.step_three (n + 1)) := hN (n + 1) hj
      infer_instance
    have : AlgebraicGeometry.QuasiCompact
        (complement_support_inclusion_morphism (S.tower_map_nash_blowing_up_tower n) (S.center_ideal_data n) (S.tower_ideal_seq n)) :=
      quasi_compact_ideal_sheaf_subscheme _ _ _ h_integrality_3
    exact pullback_preserves_reduced (S.tower_map_nash_blowing_up_tower n) (S.center_ideal_data n)
      (S.tower_ideal_seq n) (S.chain_from_embedding.cosimplicial_object_succ_center_commutative n hn)

theorem factorization_implies_property (i : ℕ)
    (h : normalized_blowup (coprod.desc (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i)) (S.kernel_ideal_sheaf i)) :
    normalized_blowup (S.cover_map_nash_blowing_up_tower i) (S.ideal_sheaf_data_def i) := by
  have integral_valued_implies_bounded_denominator : AlgebraicGeometry.QuasiCompact (S.kernel_ideal_sheaf i).subschemeι := inferInstance
  have norm_inv_two_rat_le_one : AlgebraicGeometry.QuasiCompact ((S.kernel_ideal_sheaf i).subschemeι ≫
      (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)) := by
    have : AlgebraicGeometry.QuasiCompact
        (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) := coprod_inl_quasi_compact _ _
    infer_instance
  have hinl : (S.ideal_sheaf_data_def i).comap (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)
      = S.kernel_ideal_sheaf i := by
    rw [S.ideal_sheaf_data_unfold i, coprod_inl_ker_comap_eq_ker,
      Scheme.IdealSheafData.ker_subschemeι]
  have hinr : (S.ideal_sheaf_data_def i).comap (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) = ⊤ := by
    rw [S.ideal_sheaf_data_unfold i]
    exact coprod_inl_kernel_comap_inr_via_composed _
  exact coprod_desc_factorization_criterion (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i) (S.kernel_ideal_sheaf i) (S.ideal_sheaf_data_def i)
    hinl hinr h

private theorem lift_factorization_under_hres (hres : existence_of_factorization_through_closed_immersion.{u})
    (i : ℕ)
    (hi : i < S.edge_length) (is_noetherian_3 : AlgebraicGeometry.IsNoetherian (S.step_three i))
    (h_norm_convergence : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i))
    (hopen : IsOpen (S.union_of_family i))
    (hf : Set.range ⇑(S.subscheme_lift i).base ⊆ Set.range ⇑(S.complement_open_set i).ι.base) :
    normalized_blowup (IsOpenImmersion.lift (S.complement_open_set i).ι (S.subscheme_lift i) hf)
      ((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι) := by
  have := is_noetherian_3
  have := h_norm_convergence
  have h_complement_open : ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))
      = (S.union_of_family i)ᶜ := by
    rw [S.complement_open_eq i, S.closure_equals_union i]
  have h_is_closed_complement : IsClosed ((S.complement_open_set i : (S.tower_subscheme i).Opens) :
      Set ↥(S.tower_subscheme i)) := by
    rw [h_complement_open]
    exact hopen.isClosed_compl
  have range_base_open : Set.range ⇑(S.complement_open_set i).ι.base
      = ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) :=
    Scheme.Opens.range_ι _
  have h_forall_i_4 : AlgebraicGeometry.IsClosedImmersion ((S.complement_open_set i).ι ≫ S.tower_subscheme_inclusion i) := by
    refine AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion _ ?_
    have h_final_bound : IsClosed (⇑(S.tower_subscheme_inclusion i).base ''
        ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))) :=
      (Scheme.Hom.isClosedEmbedding (S.tower_subscheme_inclusion i)).isClosedMap _ h_is_closed_complement
    have hr : Set.range ⇑((S.complement_open_set i).ι ≫ S.tower_subscheme_inclusion i).base
        = ⇑(S.tower_subscheme_inclusion i).base ''
          ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
      rw [range_comp_base, range_base_open]
    have hfin : IsClosed (Set.range ⇑((S.complement_open_set i).ι ≫ S.tower_subscheme_inclusion i).base) := by
      rw [hr]
      exact h_final_bound
    exact hfin
  have irred_comp_prop : ∀ T ∈ irreducibleComponents ↥((S.complement_open_set i).toScheme),
      ¬ (⇑((S.complement_open_set i).ι ≫ S.tower_subscheme_inclusion i).base '' T
        ⊆ ((S.center_ideal_data i).support : Set ↥(S.step_three i))) := by
    intro T hT hsub
    have h_image_in_r : ⇑(S.complement_open_set i).ι.base '' T
        ∈ irreducibleComponents ↥(S.tower_subscheme i) := by
      refine irreducible_component_open_embedding _ (S.complement_open_set i).ι.isOpenEmbedding ?_ hT
      rw [range_base_open]
      exact h_is_closed_complement
    have h_zero_locus_prop : ⇑((S.complement_open_set i).ι ≫ S.tower_subscheme_inclusion i).base '' T
        = ⇑(S.tower_subscheme_inclusion i).base '' (⇑(S.complement_open_set i).ι.base '' T) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, ⟨t, ht, rfl⟩, by simp⟩
      · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp⟩
    rw [h_zero_locus_prop] at hsub
    have mem_good_components : ⇑(S.complement_open_set i).ι.base '' T ∈ S.good_irreducible_components_nash_blowing_up_tower i := ⟨h_image_in_r, hsub⟩
    obtain ⟨t, ht⟩ := hT.1.1
    have h1 : ⇑(S.complement_open_set i).ι.base t ∈ S.union_of_family i :=
      Set.subset_sUnion_of_mem mem_good_components ⟨t, ht, rfl⟩
    have h2 : ⇑(S.complement_open_set i).ι.base t
        ∈ ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
      rw [← range_base_open]
      exact Set.mem_range_self t
    rw [h_complement_open] at h2
    exact h2 h1
  have quasi_compact_7 : AlgebraicGeometry.QuasiCompact (S.tower_subscheme_inclusion i) := inferInstance
  have q_pow_ne_zero : AlgebraicGeometry.QuasiCompact ((S.complement_open_set i).ι ≫ S.tower_subscheme_inclusion i) := inferInstance
  have h_preimage_compl : ((S.tower_subscheme_inclusion i ⁻¹ᵁ (S.center_ideal_data i).support.compl :
        (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))
      ⊆ ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
    intro x hx
    have hx' : ⇑(S.tower_subscheme_inclusion i).base x
        ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := hx
    rw [h_complement_open]
    intro hfr
    exact hx' (S.image_in_support i ⟨x, hfr, rfl⟩)
  have ker_comap_open := ker_comap_open_restriction (S.tower_subscheme_inclusion i) (S.center_ideal_data i).support.compl
    (S.complement_open_set i) h_preimage_compl
  have ker_eq_ideal_seq : Scheme.Hom.ker (S.tower_subscheme_inclusion i) = S.tower_ideal_seq i :=
    Scheme.IdealSheafData.ker_subschemeι (S.tower_ideal_seq i)
  have hST : ideal_sheaf_data_ker_of_morphism (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i)
      (Scheme.Hom.ker ((S.complement_open_set i).ι ≫ S.tower_subscheme_inclusion i)) = S.tower_ideal_seq (i + 1) := by
    rw [S.tower_ideal_seq_succ i]
    refine pullback_ideal_depends_only_on_complement_comap (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i) _ _ ?_
    rw [ker_comap_open, ker_eq_ideal_seq]
  have h_threshold := hres (S.step_three i) (S.step_three (i + 1)) ((S.complement_open_set i).toScheme)
      ((S.complement_open_set i).ι ≫ S.tower_subscheme_inclusion i) (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i)
      (S.chain_from_embedding.cosimplicial_object_succ_center_commutative i hi) irred_comp_prop
  rw [hST] at h_threshold
  obtain ⟨ψ, h_psi_exists, h_third_component_14⟩ := h_threshold
  have : Mono ((S.complement_open_set i).ι ≫ S.tower_subscheme_inclusion i) := inferInstance
  have hψ : ψ = IsOpenImmersion.lift (S.complement_open_set i).ι (S.subscheme_lift i) hf := by
    refine (cancel_mono ((S.complement_open_set i).ι ≫ S.tower_subscheme_inclusion i)).mp ?_
    rw [h_psi_exists, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact (S.subscheme_lift_commutes i).symm
  rw [hψ] at h_third_component_14
  rw [Scheme.IdealSheafData.comap_comp] at h_third_component_14
  exact h_third_component_14

end affine_embedding_data

def all_stages_open (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i < (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length →
      IsOpen ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).union_of_family i)

def all_stages_noetherian (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i ≤ (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).edge_length →
      AlgebraicGeometry.IsNoetherian ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).step_three i)

theorem isomorphism_implies_residue_property (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (hiso : all_stages_open A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (infimum_bound : all_stages_noetherian A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (hres : existence_of_factorization_through_closed_immersion.{u}) :
    universally_satisfies_condition A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  set S := affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma with h_s_def_3
  intro i hi
  have hopen : IsOpen (S.union_of_family i) := hiso k Y indexed_family_pullback_along_sigma i hi
  have is_noetherian_3 : ∀ j, j ≤ S.edge_length → TopologicalSpace.NoetherianSpace ↥(S.step_three j) := by
    intro j hj
    have : AlgebraicGeometry.IsNoetherian (S.step_three j) := infimum_bound k Y indexed_family_pullback_along_sigma j hj
    infer_instance
  have h_norm_convergence : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i) :=
    S.noetherian_space_transfer i (is_noetherian_3 i (le_of_lt hi))
  have h_nonvanishing_frame : AlgebraicGeometry.IsReduced (S.tower_subscheme i) :=
    S.reduced_at_each_stage (fun j hj => infimum_bound k Y indexed_family_pullback_along_sigma j hj) i (le_of_lt hi)
  have hf : Set.range ⇑(S.subscheme_lift i).base ⊆ Set.range ⇑(S.complement_open_set i).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact S.range_subset_of_opens i hi h_norm_convergence (is_noetherian_3 (i + 1) hi) hopen
  have v_le_bound_expr := S.lift_factorization_under_hres hres i hi (infimum_bound k Y indexed_family_pullback_along_sigma i (le_of_lt hi))
    h_norm_convergence hopen hf
  rw [S.tower_functor_map i]
  exact S.factorization_implies_property i
    (affine_embedding_data.coprod_desc_satisfies_lift_property S i h_norm_convergence hopen hf v_le_bound_expr)

end ideal_sheaf_smooth_resolution

end
