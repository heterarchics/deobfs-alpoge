import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.locally_principal_ideal_sheaf
import Background.proper_ideal_sheaf_cover
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.difference_ideal_sheaf
import Background.cosimplicial_transitions
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_restriction_2
import Background.going_down_krull_dim
import Background.smooth_base_change_finite_type
import Background.closed_open_subscheme_complement
import Background.coproduct_injection_topology
import Background.kernel_subscheme_reduced
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.noetherian_scheme_immersion
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace nash_blowing_up_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

variable (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)

theorem noetherian_at_index (i : ℕ) (hi : i ≤ S.edge_length) :
    AlgebraicGeometry.IsNoetherian (S.step_three i) := by
  have mv_poly_bounded : IsNoetherianRing ↥(CommRingCat.of k) := by
    show IsNoetherianRing k
    infer_instance
  have hspec : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.isNoetherian_Spec.mpr mv_poly_bounded
  have h_applied_lemma_2 : AlgebraicGeometry.IsNoetherian S.ambient_affine_space :=
    noetherian_of_locally_finite_type S.ambient_structure_morphism
  have h0 : AlgebraicGeometry.IsNoetherian (S.chain_from_embedding.blowup_sequence_term 0) :=
    noetherian_iso_invariant S.chain_from_embedding.isoZero.symm
  revert hi
  induction i with
  | zero =>
    intro _
    exact h0
  | succ n ih =>
    intro hi
    have hn : AlgebraicGeometry.IsNoetherian (S.chain_from_embedding.blowup_sequence_term n) :=
      ih (Nat.le_of_succ_le hi)
    exact noetherian_of_ideal_condition (S.chain_from_embedding.cosimplicial_object_succ_center_commutative n hi)

theorem subscheme_from_ideal_sheaf (j : ℕ) :
    S.tower_subscheme_inclusion j = (S.tower_ideal_seq j).subschemeι := rfl

private theorem noetherian_closed_immersion
    {Z X : Scheme.{u}} (f : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥X) :
    TopologicalSpace.NoetherianSpace ↥Z := by
  have := h
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f
  exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.toIsEmbedding.toIsInducing.noetherianSpace

theorem noetherian_space_transfer (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.step_three j)) :
    TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme j) :=
  noetherian_closed_immersion (S.tower_ideal_seq j).subschemeι h

theorem quasi_compact_from_noetherian (i : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.step_three (i + 1))) :
    AlgebraicGeometry.QuasiCompact
      (complement_support_inclusion_morphism (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i) (S.tower_ideal_seq i)) := by
  have := h
  exact quasi_compact_ideal_sheaf_subscheme _ _ _

def open_set_as_opens (i : ℕ) (h : IsOpen (S.union_of_family i)) : (S.tower_subscheme i).Opens :=
  ⟨S.union_of_family i, h⟩

theorem open_set_coercion_eq (i : ℕ) (h : IsOpen (S.union_of_family i)) :
    ((S.open_set_as_opens i h : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) =
      S.union_of_family i := rfl

theorem disjoint_open_closed_decomposition (i : ℕ) (h : IsOpen (S.union_of_family i))
    (_hn : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i)) :
    Disjoint ((S.open_set_as_opens i h : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))
      ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ S.union_of_family i := hx
  have h2 : x ∈ closure (S.union_of_family i) := subset_closure h1
  exact hx' h2

theorem open_cover_by_complement (i : ℕ) (h : IsOpen (S.union_of_family i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i)) :
    ((S.open_set_as_opens i h : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) ∪
        ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) = Set.univ := by
  have := hn
  rw [S.open_set_coercion_eq i h, S.complement_open_eq i, S.closure_equals_union i]
  exact Set.union_compl_self _

theorem complementary_open_sets (i : ℕ) (h : IsOpen (S.union_of_family i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i)) :
    IsCompl (S.open_set_as_opens i h) (S.complement_open_set i) := by
  have hd := S.disjoint_open_closed_decomposition i h hn
  have hu := S.open_cover_by_complement i h hn
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      ← Set.disjoint_iff_inter_eq_empty]
    exact hd
  · rw [codisjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]
    exact hu

theorem open_is_complement_of_closed (i : ℕ) :
    ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) =
      ((S.closure_as_closed_set i : TopologicalSpace.Closeds ↥(S.tower_subscheme i)) :
        Set ↥(S.tower_subscheme i))ᶜ := rfl

theorem open_set_is_closed (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i))
    (h : IsOpen (S.union_of_family i)) :
    IsClosed ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
  have := hn
  have hc : ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))
      = (S.union_of_family i)ᶜ := by
    rw [S.open_is_complement_of_closed i, S.closure_equals_union i]
  rw [hc]
  exact isClosed_compl_iff.mpr h

theorem image_in_support (i : ℕ) :
    ⇑(S.tower_subscheme_inclusion i).base '' (S.union_of_family i) ⊆
      ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
  rintro x ⟨y, hy, rfl⟩
  rw [S.union_of_family_eq i, Set.mem_sUnion] at hy
  obtain ⟨C, hC, h_c_exists_2⟩ := hy
  exact ((S.good_irreducible_components_iff_nash_blowing_up_tower i C).mp hC).2 ⟨y, h_c_exists_2, rfl⟩

theorem support_in_open_set (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i))
    (h : IsOpen (S.union_of_family i)) :
    ((S.kernel_ideal_sheaf i).support : Set ↥(S.tower_subscheme i)) ⊆
      ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
  have := hn
  have co_intertwining : ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) =
      (S.union_of_family i)ᶜ := by
    rw [S.complement_open_eq i, S.closure_equals_union i]
  have h_map_injective := (S.complement_open_set i).ι.isOpenEmbedding
  have nonnegativity_bound := h_map_injective.toIsEmbedding.toIsInducing.noetherianSpace
  have h_det_norm_eq := noetherian_closed_immersion
    ((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι nonnegativity_bound
  have hqc : AlgebraicGeometry.QuasiCompact
      (((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι ≫
        (S.complement_open_set i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hr : Set.range ⇑(S.complement_open_set i).ι.base =
      ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) :=
    (S.complement_open_set i).range_ι
  rw [S.kernel_ideal_sheaf_eq i, Scheme.Hom.support_ker, co_intertwining]
  refine closure_minimal ?_ h.isClosed_compl
  rintro y ⟨z, rfl⟩
  rw [← co_intertwining, ← hr]
  exact ⟨_, rfl⟩

theorem reduced_at_each_stage [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j))
    (i : ℕ) (hi : i ≤ S.edge_length) :
    AlgebraicGeometry.IsReduced (S.tower_subscheme i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have hq : AlgebraicGeometry.QuasiCompact S.emb := inferInstance
    have norm_inv_two_rat_le_one : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.chain_from_embedding.isoZero.inv) :=
      inferInstance
    exact kernel_subscheme_is_reduced (S.emb ≫ S.chain_from_embedding.isoZero.inv)
  | succ n ih =>
    intro hi
    have h_main_bound_3 : AlgebraicGeometry.IsReduced (S.tower_ideal_seq n).subscheme :=
      ih (Nat.le_of_succ_le hi)
    have hno : AlgebraicGeometry.IsNoetherian (S.step_three (n + 1)) := hN (n + 1) hi
    have hqc : AlgebraicGeometry.QuasiCompact
        (complement_support_inclusion_morphism (S.tower_map_nash_blowing_up_tower n) (S.center_ideal_data n) (S.tower_ideal_seq n)) :=
      ideal_sheaf_smooth_resolution.pullback_ideal_quasi_compact_locally_noetherian
        (S.tower_map_nash_blowing_up_tower n) (S.center_ideal_data n) (S.tower_ideal_seq n)
    exact pullback_preserves_reduced (S.tower_map_nash_blowing_up_tower n) (S.center_ideal_data n)
      (S.tower_ideal_seq n) (S.chain_from_embedding.cosimplicial_object_succ_center_commutative n hi)

private theorem coprod_inl_range_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base z) = a.base z := by
      have h := congrArg (fun f : A ⟶ X => f.base z) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact ha z
  · intro z hz
    by_contra h_z_eq_neg_sum
    have hz2 : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [coprod_inr_range_compl_inl_range]
      exact h_z_eq_neg_sum
    obtain ⟨y, rfl⟩ := hz2
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj hz (hb y)

private theorem coprod_inr_range_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact hb y
  · intro z hz
    rw [coprod_inr_range_compl_inl_range]
    intro h_eval_vanishes
    obtain ⟨x, rfl⟩ := h_eval_vanishes
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
      have h := congrArg (fun f : A ⟶ X => f.base x) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj (ha x) hz

private theorem vanishing_ideal_subscheme_iso {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] (C : X.Opens)
    (hC : IsClosed ((C : Set ↥X))) (J : X.IdealSheafData)
    (left_kernel_of_one_minus_eps : J = Scheme.IdealSheafData.vanishingIdeal
      (⟨(C : Set ↥X), hC⟩ : TopologicalSpace.Closeds ↥X)) :
    ∃ e : J.subscheme ≅ C.toScheme, e.hom ≫ C.ι = J.subschemeι := by
  subst left_kernel_of_one_minus_eps
  exact closed_open_iso_vanishing_ideal_subscheme C hC

private theorem lift_property_comap {X X₁ S₀ : Scheme.{u}} (j : S₀ ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [Mono j]
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (hπ : normalized_blowup π Z) (D : X.IdealSheafData) (hD : Scheme.Hom.ker j = D)
    (q : (ideal_sheaf_data_ker_of_morphism π Z D).subscheme ⟶ S₀)
    (hq : q ≫ j = (ideal_sheaf_data_ker_of_morphism π Z D).subschemeι ≫ π) :
    normalized_blowup q (Z.comap j) := by
  subst hD
  have h2 := ideal_sheaf_pullback_commutes j π Z
  have h3 : q = ideal_sheaf_pullback_to_closed_subscheme j π Z := by
    rw [← cancel_mono j, hq, h2]
  rw [h3]
  exact ideal_sheaf_pullback_preserves_property j π Z hπ

private theorem coprod_desc_lift_property {A A' F : Scheme.{u}} (g : A' ⟶ A) (j : F ⟶ A)
    (I : A.IdealSheafData) (V W : A.Opens)
    (hdisj : Disjoint ((V : Set ↥A)) ((W : Set ↥A)))
    (hcov : (V : Set ↥A) ∪ (W : Set ↥A) = Set.univ)
    (hgV : ∀ x : ↥A', g.base x ∈ (V : Set ↥A))
    (pow_j_le_w : ∀ y : ↥F, j.base y ∈ (W : Set ↥A))
    (e : F ≅ W.toScheme) (he : e.hom ≫ W.ι = j)
    (h_deriv_integrable : I.comap W.ι = ⊤)
    (g_in_v : A' ⟶ V.toScheme) (coeff_eval_eq : g_in_v ≫ V.ι = g)
    (blowup_down : normalized_blowup g_in_v (I.comap V.ι)) :
    normalized_blowup (coprod.desc g j) I := by
  have lead_neq_r : Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact coprod_inl_range_preimage g j _ _ hdisj hgV pow_j_le_w
  have h_r_le_r_prime : Set.range ⇑(coprod.inr : F ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ W).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact coprod_inr_range_preimage g j _ _ hdisj hgV pow_j_le_w
  obtain ⟨δ, hδ⟩ : ∃ δ : A' ≅ (coprod.desc g j ⁻¹ᵁ V).toScheme,
      δ.hom ≫ (coprod.desc g j ⁻¹ᵁ V).ι = (coprod.inl : A' ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ lead_neq_r, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ lead_neq_r⟩
  obtain ⟨ε, hε⟩ : ∃ ε : F ≅ (coprod.desc g j ⁻¹ᵁ W).toScheme,
      ε.hom ≫ (coprod.desc g j ⁻¹ᵁ W).ι = (coprod.inr : F ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_r_le_r_prime, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_r_le_r_prime⟩
  have cross_product_proportionality : δ.hom ≫ (coprod.desc g j ∣_ V) = g_in_v := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hδ,
      coprod.inl_desc, coeff_eval_eq]
  have graded_eigenvector_fixed : ε.hom ≫ (coprod.desc g j ∣_ W) = e.hom := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hε,
      coprod.inr_desc, he]
  have hV : normalized_blowup (coprod.desc g j ∣_ V) (I.comap V.ι) := by
    have hb := blowup_down.admissible_composed_with_iso δ.symm
    rw [← cross_product_proportionality, Iso.symm_hom, Iso.inv_hom_id_assoc] at hb
    exact hb
  have h_is_iso_4 : IsIso (coprod.desc g j ∣_ W) := by
    have hw : (coprod.desc g j ∣_ W) = ε.inv ≫ e.hom := by
      rw [← graded_eigenvector_fixed, Iso.inv_hom_id_assoc]
    rw [hw]
    infer_instance
  have hW : normalized_blowup (coprod.desc g j ∣_ W) (I.comap W.ι) := by
    rw [h_deriv_integrable]
    exact normalized_blowup.iso_preserves_top_ideal _
  have open_immersion_iso : ∀ b : Bool,
      IsOpenImmersion (Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion V.ι)
    · exact (inferInstance : IsOpenImmersion W.ι)
  refine normalized_blowup.normalized_blowup_local_check (coprod.desc g j) I
      (fun b : Bool => Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b)
      (fun b : Bool => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) ?_ ?_
  · intro x
    by_cases hx : x ∈ (V : Set ↥A)
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑V.ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑W.ι.base
      rw [Scheme.Opens.range_ι]
      have hxu : x ∈ (V : Set ↥A) ∪ (W : Set ↥A) := by rw [hcov]; trivial
      exact hxu.resolve_left hx
  · intro b
    cases b
    · show normalized_blowup (pullback.snd (coprod.desc g j) V.ι) (I.comap V.ι)
      have hb := hV.admissible_composed_with_iso (pullbackRestrictIsoRestrict (coprod.desc g j) V)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb
    · show normalized_blowup (pullback.snd (coprod.desc g j) W.ι) (I.comap W.ι)
      have hb := hW.admissible_composed_with_iso (pullbackRestrictIsoRestrict (coprod.desc g j) W)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb

theorem coprod_desc_satisfies_lift_property [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (i : ℕ) (hi : i < S.edge_length)
    (h : IsOpen (S.union_of_family i))
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) :
    normalized_blowup (coprod.desc (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i)) (S.kernel_ideal_sheaf i) := by
  have quadratic_form_real_part_nonnegativity : AlgebraicGeometry.IsNoetherian (S.step_three i) := hN i hi.le
  have hn1 : AlgebraicGeometry.IsNoetherian (S.step_three (i + 1)) := hN (i + 1) hi
  have noetherian_inst : TopologicalSpace.NoetherianSpace ↥(S.step_three i) := inferInstance
  have h_noetherian_tower_2 : TopologicalSpace.NoetherianSpace ↥(S.step_three (i + 1)) := inferInstance
  have h_noetherian_3 : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i) :=
    S.noetherian_space_transfer i noetherian_inst
  have h_noetherian_tower : TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme (i + 1)) :=
    S.noetherian_space_transfer (i + 1) h_noetherian_tower_2
  have h_main_bound_3 : AlgebraicGeometry.IsReduced (S.tower_subscheme i) :=
    S.reduced_at_each_stage hN i hi.le
  have h_quasi_compact_2 : AlgebraicGeometry.QuasiCompact
      (complement_support_inclusion_morphism (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i) (S.tower_ideal_seq i)) :=
    S.quasi_compact_from_noetherian i h_noetherian_tower_2
  have hUc : IsClosed ((S.open_set_as_opens i h : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
    rw [S.open_set_coercion_eq i h]
    exact S.union_is_closed i
  have hFI : S.vanishing_ideal_data i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.open_set_as_opens i h : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)), hUc⟩ :
            TopologicalSpace.Closeds ↥(S.tower_subscheme i)) := by
    rw [S.vanishing_ideal_eq i]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    show ((S.closure_as_closed_set i : TopologicalSpace.Closeds ↥(S.tower_subscheme i)) :
        Set ↥(S.tower_subscheme i)) =
      ((S.open_set_as_opens i h : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))
    rw [S.closure_equals_union i, S.open_set_coercion_eq i h]
  obtain ⟨e, he⟩ := vanishing_ideal_subscheme_iso (S.open_set_as_opens i h) hUc
    (S.vanishing_ideal_data i) hFI
  have blowup_lift : normalized_blowup (S.subscheme_lift i) (S.ideal_sheaf_comap i) := by
    have hln : AlgebraicGeometry.IsLocallyNoetherian (S.step_three (i + 1)) := inferInstance
    have hmono : Mono (S.tower_subscheme_inclusion i) := inferInstance
    exact lift_property_comap (S.tower_subscheme_inclusion i) (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i)
      (S.chain_from_embedding.cosimplicial_object_succ_center_commutative i hi) (S.tower_ideal_seq i) (by simp) (S.subscheme_lift i)
      (S.subscheme_lift_commutes i)
  have mem_v_all : ∀ x : ↥(S.tower_subscheme (i + 1)),
      (S.subscheme_lift i).base x ∈
        ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
    have h_closed_compl : IsClosed ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) :=
      S.open_set_is_closed i h_noetherian_3 h
    have h_image_closed : IsClosed (⇑(S.tower_subscheme_inclusion i).base ''
        ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))) :=
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.tower_subscheme_inclusion i)).isClosedMap _ h_closed_compl
    have hsub : (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
          ((S.center_ideal_data i).support : Set ↥(S.step_three i)))
        ⊆ ⇑(S.tower_subscheme_inclusion i).base ''
            ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
      rintro y ⟨hy, hy2⟩
      rw [← Scheme.IdealSheafData.range_subschemeι] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨z, ?_, rfl⟩
      by_contra hz
      refine absurd (S.image_in_support i ⟨z, ?_, rfl⟩) hy2
      have hz' : z ∈ ((S.closure_as_closed_set i : TopologicalSpace.Closeds ↥(S.tower_subscheme i)) :
          Set ↥(S.tower_subscheme i)) := by
        by_contra hz2
        exact hz (by rw [S.complement_open_eq i]; exact hz2)
      rw [S.closure_equals_union i] at hz'
      exact hz'
    intro x
    have h1 : (S.tower_subscheme_inclusion (i + 1)).base x ∈
        ((S.tower_ideal_seq (i + 1)).support : Set ↥(S.step_three (i + 1))) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    rw [S.tower_ideal_seq_succ i,
      ideal_sheaf_map_support_eq_closure (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i) (S.tower_ideal_seq i)] at h1
    have h2 : closure (⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
          (((S.tower_ideal_seq i).support : Set ↥(S.step_three i)) \
            ((S.center_ideal_data i).support : Set ↥(S.step_three i))))
        ⊆ ⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹' (⇑(S.tower_subscheme_inclusion i).base ''
            ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i))) :=
      closure_minimal (Set.preimage_mono hsub)
        (h_image_closed.preimage (S.tower_map_nash_blowing_up_tower i).base.hom.continuous)
    obtain ⟨v, ratio_le_sum_cross, h_index_prop⟩ := h2 h1
    have h3 : (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base x)
        = (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base x) := by
      have hc := congrArg (fun f : S.tower_subscheme (i + 1) ⟶ S.step_three i => f.base x)
        (S.subscheme_lift_commutes i)
      simpa using hc
    have h4 : (S.tower_subscheme_inclusion i).base v = (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base x) := by
      rw [h3, h_index_prop]
    have h5 := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.tower_subscheme_inclusion i)).injective h4
    rw [← h5]
    exact ratio_le_sum_cross
  have h_range_base : Set.range ⇑(𝟙 (S.tower_subscheme (i + 1))).base
      = Set.range ⇑(S.subscheme_lift i ⁻¹ᵁ (S.complement_open_set i)).ι.base := by
    rw [Scheme.Opens.range_ι]
    have hA : Set.range ⇑(𝟙 (S.tower_subscheme (i + 1))).base = Set.univ := by simp
    rw [hA]
    symm
    rw [Set.eq_univ_iff_forall]
    intro z
    exact mem_v_all z
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.tower_subscheme (i + 1) ≅ (S.subscheme_lift i ⁻¹ᵁ (S.complement_open_set i)).toScheme,
      ζ.hom ≫ (S.subscheme_lift i ⁻¹ᵁ (S.complement_open_set i)).ι = 𝟙 (S.tower_subscheme (i + 1)) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ h_range_base, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ h_range_base⟩
  have coeff_eval_eq : (ζ.hom ≫ (S.subscheme_lift i ∣_ (S.complement_open_set i))) ≫ (S.complement_open_set i).ι
      = S.subscheme_lift i := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hζ, Category.id_comp]
  have nonnegativity_bound : TopologicalSpace.NoetherianSpace ↥((S.complement_open_set i).toScheme) :=
    ((S.complement_open_set i).ι.isOpenEmbedding).toIsEmbedding.toIsInducing.noetherianSpace
  have h_det_norm_eq : TopologicalSpace.NoetherianSpace
      ↥(((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subscheme) :=
    noetherian_closed_immersion
      ((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι nonnegativity_bound
  have integral_valued_implies_bounded_denominator : AlgebraicGeometry.QuasiCompact
      (((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have norm_inv_two_rat_le_one : AlgebraicGeometry.QuasiCompact
      ((((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι) ≫
        (S.complement_open_set i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have h_t_prop : (S.kernel_ideal_sheaf i).comap (S.complement_open_set i).ι
      = (S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι := by
    rw [S.kernel_ideal_sheaf_eq i]
    exact ker_comap_subscheme_open_immersion _ _
  have normalized_blowup_lift : normalized_blowup (ζ.hom ≫ (S.subscheme_lift i ∣_ (S.complement_open_set i)))
      ((S.kernel_ideal_sheaf i).comap (S.complement_open_set i).ι) := by
    rw [h_t_prop]
    exact (blowup_lift.flatness_restrict (S.complement_open_set i)).admissible_composed_with_iso ζ
  have h_deriv_integrable : (S.kernel_ideal_sheaf i).comap (S.open_set_as_opens i h).ι = ⊤ := by
    refine comap_top_of_disjoint_support _ _ ?_
    intro x hx
    have h1 : (S.open_set_as_opens i h).ι.base x ∈
        ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) :=
      S.support_in_open_set i h_noetherian_3 h hx
    have h2 : (S.open_set_as_opens i h).ι.base x ∈
        ((S.open_set_as_opens i h : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp (S.disjoint_open_closed_decomposition i h h_noetherian_3) h2 h1
  refine coprod_desc_lift_property (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i) (S.kernel_ideal_sheaf i)
      (S.complement_open_set i) (S.open_set_as_opens i h) ((S.disjoint_open_closed_decomposition i h h_noetherian_3).symm)
      ?_ mem_v_all ?_ e he h_deriv_integrable (ζ.hom ≫ (S.subscheme_lift i ∣_ (S.complement_open_set i))) coeff_eval_eq normalized_blowup_lift
  · rw [Set.union_comm]
    exact S.open_cover_by_complement i h h_noetherian_3
  · intro y
    have hy : (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i).base y ∈ Set.range ⇑(S.open_set_as_opens i h).ι.base := by
      refine ⟨e.hom.base y, ?_⟩
      have hc := congrArg (fun f : (S.vanishing_ideal_data i).subscheme ⟶ S.tower_subscheme i => f.base y) he
      simpa using hc
    rwa [Scheme.Opens.range_ι] at hy

private def coprod_assoc_forward (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ⟶ (A ⨿ F) ⨿ T :=
  coprod.desc ((coprod.inl : A ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T))
    (coprod.desc (coprod.inr : T ⟶ (A ⨿ F) ⨿ T)
      ((coprod.inr : F ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T)))

private def coprod_assoc_inverse (A F T : Scheme.{u}) : (A ⨿ F) ⨿ T ⟶ A ⨿ (T ⨿ F) :=
  coprod.desc
    (coprod.desc (coprod.inl : A ⟶ A ⨿ (T ⨿ F))
      ((coprod.inr : F ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F))))
    ((coprod.inl : T ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F)))

private def coprod_assoc_iso (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ≅ (A ⨿ F) ⨿ T where
  hom := coprod_assoc_forward A F T
  inv := coprod_assoc_inverse A F T
  hom_inv_id := by
    refine coprod.hom_ext ?_ ?_
    · simp [coprod_assoc_forward, coprod_assoc_inverse, coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprod_assoc_forward, coprod_assoc_inverse, coprod.inl_desc, coprod.inr_desc]
  inv_hom_id := by
    refine coprod.hom_ext ?_ ?_
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprod_assoc_forward, coprod_assoc_inverse, coprod.inl_desc, coprod.inr_desc]
    · simp [coprod_assoc_forward, coprod_assoc_inverse, coprod.inl_desc, coprod.inr_desc]

private theorem coprod_assoc_iso_hom_eq (A F T : Scheme.{u}) :
    (coprod_assoc_iso A F T).hom = coprod_assoc_forward A F T := rfl

theorem factorization_implies_property (i : ℕ)
    (h : normalized_blowup (coprod.desc (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i)) (S.kernel_ideal_sheaf i)) :
    normalized_blowup (S.cover_map_nash_blowing_up_tower i) (S.ideal_sheaf_data_def i) := by
  have integral_valued_implies_bounded_denominator : AlgebraicGeometry.QuasiCompact (S.kernel_ideal_sheaf i).subschemeι := inferInstance
  have norm_inv_two_rat_le_one : AlgebraicGeometry.QuasiCompact
      ((S.kernel_ideal_sheaf i).subschemeι ≫
        (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)) := inferInstance
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker (S.kernel_ideal_sheaf i).subschemeι = S.kernel_ideal_sheaf i := by simp
  have hl : (S.ideal_sheaf_data_def i).comap (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)
      = S.kernel_ideal_sheaf i := by
    rw [S.ideal_sheaf_data_unfold i,
      coprod_inl_ker_comap_eq_ker (Y := S.partial_sup_colimit i) (S.kernel_ideal_sheaf i).subschemeι, existence_of_differentiable_determinant_function]
  have hr : (S.ideal_sheaf_data_def i).comap (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i) = ⊤ := by
    rw [S.ideal_sheaf_data_unfold i,
      coprod_inl_kernel_comap_inr_via_composed (Y := S.partial_sup_colimit i) (S.kernel_ideal_sheaf i).subschemeι]
  have h₁ : normalized_blowup (coprod.desc (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i))
      ((S.ideal_sheaf_data_def i).comap (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)) := by
    rw [hl]; exact h
  have h₂ : normalized_blowup (𝟙 (S.partial_sup_colimit i))
      ((S.ideal_sheaf_data_def i).comap (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i)) := by
    rw [hr]; exact identity_preserves_top_ideal _
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := normalized_blowup.ideal_sheaf_coprod_decomposition h₁ h₂
  have hcomp :
      (coprod_assoc_iso (S.tower_subscheme (i + 1)) (S.vanishing_subscheme_nash_blowing_up_tower i) (S.partial_sup_colimit i)).hom ≫
          coprod.map (coprod.desc (S.subscheme_lift i) (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i)) (𝟙 (S.partial_sup_colimit i)) =
        S.cover_map_nash_blowing_up_tower i := by
    refine coprod.hom_ext ?_ ?_
    · simp [coprod_assoc_iso_hom_eq, coprod_assoc_forward, nash_blowing_up_data.cover_map_nash_blowing_up_tower,
        coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprod_assoc_iso_hom_eq, coprod_assoc_forward, nash_blowing_up_data.cover_map_nash_blowing_up_tower,
          coprod.inl_desc, coprod.inr_desc]
  have hfin := map_commutes_homogeneous_component_linear_forms_and_integrality_conditions.admissible_composed_with_iso
    (coprod_assoc_iso (S.tower_subscheme (i + 1)) (S.vanishing_subscheme_nash_blowing_up_tower i) (S.partial_sup_colimit i))
  rw [hcomp] at hfin
  exact hfin

end nash_blowing_up_data

def nash_blowing_up_data.covers_by_opens {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) : Prop :=
  ∀ i < S.edge_length, IsOpen (S.union_of_family i)

def nash_blowing_up_data.noetherian_stalks {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) : Prop :=
  ∀ i ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three i)

theorem open_noetherian_implies_tower_center_condition {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)
    (hiso : nash_blowing_up_data.covers_by_opens S) (infimum_bound : nash_blowing_up_data.noetherian_stalks S) :
    S.tower_center_condition := by
  intro i hi
  rw [S.tower_functor_map i]
  exact nash_blowing_up_data.factorization_implies_property S i
    (nash_blowing_up_data.coprod_desc_satisfies_lift_property S i hi (hiso i hi) infimum_bound)

def has_open_cover_property (A : smooth_ideal_sheaf_data_family.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma),
    nash_blowing_up_data.covers_by_opens (D.extend_data_with_ambient A)

theorem noetherian_from_construction (A : smooth_ideal_sheaf_data_family.{u}) (k : Type u) [Field k] [CharZero k]
    (Y : Scheme.{u}) (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) :
    nash_blowing_up_data.noetherian_stalks (D.extend_data_with_ambient A) := by
  intro i hi
  exact nash_blowing_up_data.noetherian_at_index (D.extend_data_with_ambient A) i hi

theorem open_cover_implies_property_for_all_data (A : smooth_ideal_sheaf_data_family.{u}) (h : has_open_cover_property A) :
    property_holds_for_all_data A := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _ D
  exact open_noetherian_implies_tower_center_condition (D.extend_data_with_ambient A) (h k Y indexed_family_pullback_along_sigma D)
    (noetherian_from_construction A k Y indexed_family_pullback_along_sigma D)

def vanishing_ideal_of_image {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem vanishing_ideal_of_image_unfold {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    vanishing_ideal_of_image f C =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X) := rfl

theorem vanishing_ideal_support_is_closure {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    ((vanishing_ideal_of_image f C).support : Set ↥X) = closure (⇑f.base '' C) := by
  rw [vanishing_ideal_of_image_unfold]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem vanishing_ideal_support_is_image {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z)
    (hC : IsClosed (⇑f.base '' C)) :
    ((vanishing_ideal_of_image f C).support : Set ↥X) = ⇑f.base '' C := by
  rw [vanishing_ideal_support_is_closure f C, hC.closure_eq]

theorem irreducible_component_is_clopen_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X)
    (hC : C ∈ irreducibleComponents ↥X) : IsClopen C :=
  smooth_over_field_irreducible_component_clopen p inferInstance hC

theorem smooth_vanishing_subscheme {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X) (hC : IsClopen C) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.isClosed⟩ : TopologicalSpace.Closeds ↥X)).subschemeι ≫ p) := by
  have h_proper_analytic_action_3 : AlgebraicGeometry.IsReduced X := smooth_over_field_implies_reduced_instance p
  obtain ⟨e, he⟩ := closed_open_iso_vanishing_ideal_subscheme
    (⟨C, hC.isOpen⟩ : X.Opens) hC.isClosed
  have key : AlgebraicGeometry.Smooth
      ((e.hom ≫ Scheme.Opens.ι (⟨C, hC.isOpen⟩ : X.Opens)) ≫ p) := inferInstance
  rw [he] at key
  exact key

namespace nash_blowing_up_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

variable (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)

def stage_map_to_spec_k (i : ℕ) : S.step_three i ⟶ Spec (CommRingCat.of k) :=
  S.chain_from_embedding.stratum_inclusion i ≫ S.ambient_structure_morphism

theorem stage_map_to_spec_k_simp (i : ℕ) :
    S.stage_map_to_spec_k i = S.chain_from_embedding.stratum_inclusion i ≫ S.ambient_structure_morphism := rfl

def def_nash_blowing_up_tower (i : ℕ) : S.tower_subscheme i ⟶ Spec (CommRingCat.of k) :=
  S.tower_subscheme_inclusion i ≫ S.stage_map_to_spec_k i

theorem unfold_nash_blowing_up_tower (i : ℕ) :
    S.def_nash_blowing_up_tower i = S.tower_subscheme_inclusion i ≫ S.stage_map_to_spec_k i := rfl

theorem locally_finite_type_nash_blowing_up_tower_2 (i : ℕ) (hi : i ≤ S.edge_length) :
    AlgebraicGeometry.LocallyOfFiniteType (S.stage_map_to_spec_k i) := by
  have key : ∀ j : ℕ, j ≤ S.edge_length →
      AlgebraicGeometry.LocallyOfFiniteType (S.chain_from_embedding.stratum_inclusion j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [blowup_sequence.tower_iso_zero_at_zero]
      infer_instance
    | succ n ih =>
      intro hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (S.chain_from_embedding.stratum_inclusion n) :=
        ih (Nat.le_of_succ_le hn)
      have hno : AlgebraicGeometry.IsNoetherian (S.step_three n) :=
        S.noetherian_at_index n (Nat.le_of_succ_le hn)
      have log_height_div : AlgebraicGeometry.IsProper (S.chain_from_embedding.blowup_sequence_step n) :=
        normalized_blowup_is_proper (S.step_three n) (S.step_three (n + 1)) (S.chain_from_embedding.blowup_sequence_step n)
          (S.center_ideal_data n) (S.chain_from_embedding.cosimplicial_object_succ_center_commutative n hn)
      have loc_finite_type : AlgebraicGeometry.LocallyOfFiniteType (S.chain_from_embedding.blowup_sequence_step n) :=
        inferInstance
      rw [blowup_sequence.cosimplicial_object_succ_zeroth_map]
      infer_instance
  have := key i hi
  rw [S.stage_map_to_spec_k_simp i]
  infer_instance

theorem locally_finite_type_nash_blowing_up_tower_3 (i : ℕ) (hi : i ≤ S.edge_length) :
    AlgebraicGeometry.LocallyOfFiniteType (S.def_nash_blowing_up_tower i) := by
  have h_pos_zero_two : AlgebraicGeometry.LocallyOfFiniteType (S.stage_map_to_spec_k i) :=
    S.locally_finite_type_nash_blowing_up_tower_2 i hi
  have hι : AlgebraicGeometry.LocallyOfFiniteType (S.tower_subscheme_inclusion i) := inferInstance
  rw [S.unfold_nash_blowing_up_tower i]
  infer_instance

end nash_blowing_up_data

end ideal_sheaf_smooth_resolution

end
