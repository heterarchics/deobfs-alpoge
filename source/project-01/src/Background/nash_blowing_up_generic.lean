import Mathlib
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.complement_support_schemes
import Background.scheme_closed_subset_maps
import Background.stalk_ideal_germ
import Background.smooth_base_change_finite_type
import Background.ideal_sheaf_pullback
import Background.irreducible_topology_properties
import Background.stratification_admissibility
import Background.ideal_sheaf_valuation
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.divisor_cover_construction
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.noetherian_scheme_filtration
import Background.noetherian_scheme_chain
import Background.nash_blowing_up_tower
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem base_composition_pointwise {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

namespace nash_blowing_up_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

def generic_point_condition_nash_blowing_up_tower (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) : ∀ (i : ℕ), ↥(S.step_three i) → Prop
  | 0 => fun _ => True
  | (i + 1) => fun x =>
      (S.tower_map_nash_blowing_up_tower i).base x ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) ∧
        generic_point_condition_nash_blowing_up_tower S i ((S.tower_map_nash_blowing_up_tower i).base x)

@[simp] theorem base_point_in_set_zero (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (x : ↥(S.step_three 0)) : S.generic_point_condition_nash_blowing_up_tower 0 x := trivial

@[simp] theorem membership_succ_iff (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (i : ℕ) (x : ↥(S.step_three (i + 1))) :
    S.generic_point_condition_nash_blowing_up_tower (i + 1) x ↔
      ((S.tower_map_nash_blowing_up_tower i).base x ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) ∧
        S.generic_point_condition_nash_blowing_up_tower i ((S.tower_map_nash_blowing_up_tower i).base x)) :=
  Iff.rfl

private theorem generic_point_in_predicate_private [AlgebraicGeometry.IsReduced Y]
    (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) :
    ∀ (i : ℕ), i ≤ S.edge_length → ∀ C : Set ↥(S.tower_subscheme i),
      C ∈ irreducibleComponents ↥(S.tower_subscheme i) →
      ∀ ξ : ↥(S.tower_subscheme i), IsGenericPoint ξ C →
      S.generic_point_condition_nash_blowing_up_tower i ((S.tower_subscheme_inclusion i).base ξ) := by
  intro i
  induction i with
  | zero =>
    intro _ _ _ _ _
    exact S.base_point_in_set_zero _
  | succ i ih =>
    intro hi C hC ξ hξ
    have hi' : i < S.edge_length := Nat.lt_of_succ_le hi
    obtain ⟨C', hC', eta_bound, hfr⟩ := S.irreducible_component_maps_outside_bad_locus hN i hi' C hC ξ hξ
    have key : (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base ξ)
        = (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base ξ) := by
      have h : (S.subscheme_lift i ≫ S.tower_subscheme_inclusion i).base ξ
          = (S.tower_subscheme_inclusion (i + 1) ≫ S.tower_map_nash_blowing_up_tower i).base ξ := by
        rw [S.subscheme_lift_commutes i]
      simpa using h
    refine (S.membership_succ_iff i _).mpr ⟨?_, ?_⟩
    · rw [← key]
      exact S.generic_point_image_outside_support i C' hC' hfr _ eta_bound
    · rw [← key]
      exact ih (Nat.le_of_succ_le hi) C' hC' _ eta_bound

theorem generic_point_in_predicate [AlgebraicGeometry.IsReduced Y] (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)
    (hN : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) (i : ℕ) (hi : i ≤ S.edge_length)
    (C : Set ↥(S.tower_subscheme i)) (hC : C ∈ irreducibleComponents ↥(S.tower_subscheme i))
    (ξ : ↥(S.tower_subscheme i)) (hξ : IsGenericPoint ξ C) :
    S.generic_point_condition_nash_blowing_up_tower i ((S.tower_subscheme_inclusion i).base ξ) :=
  generic_point_in_predicate_private S hN i hi C hC ξ hξ

theorem open_immersion_from_preimage (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (i : ℕ) (hi : i < S.edge_length)
    (U : (S.step_three (i + 1)).Opens)
    (hU : (U : Set ↥(S.step_three (i + 1))) ⊆
      ⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹' ((S.complement_support_opens i : (S.step_three i).Opens) : Set ↥(S.step_three i))) :
    AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.tower_map_nash_blowing_up_tower i) := by
  have : CategoryTheory.IsIso (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) :=
    S.base_map_restricted_to_opens_is_iso i hi
  have : AlgebraicGeometry.IsOpenImmersion (S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) := inferInstance
  have hle : U ≤ (TopologicalSpace.Opens.map (S.tower_map_nash_blowing_up_tower i).base).obj (S.complement_support_opens i) := by
    intro x hx
    exact hU hx
  have key : (S.step_three (i + 1)).homOfLE hle ≫
      ((S.tower_map_nash_blowing_up_tower i ∣_ S.complement_support_opens i) ≫ (S.complement_support_opens i).ι) = U.ι ≫ S.tower_map_nash_blowing_up_tower i := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← CategoryTheory.Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  rw [← key]
  infer_instance

theorem image_containment_under_transition (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (i : ℕ)
    (C : Set ↥(S.tower_subscheme (i + 1))) (η : ↥(S.tower_subscheme (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.tower_subscheme i)) (eta_bound : IsGenericPoint ((S.subscheme_lift i).base η) C')
    (x : ↥(S.step_three (i + 1))) (hx : x ∈ ⇑(S.tower_subscheme_inclusion (i + 1)).base '' C) :
    (S.tower_map_nash_blowing_up_tower i).base x ∈ ⇑(S.tower_subscheme_inclusion i).base '' C' := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hcont : Continuous ⇑(S.subscheme_lift i).base := (S.subscheme_lift i).base.hom.continuous
  have generic_pt_in_c : closure ({η} : Set ↥(S.tower_subscheme (i + 1))) = C := hη
  have obtained_c : closure ({(S.subscheme_lift i).base η} : Set ↥(S.tower_subscheme i)) = C' := eta_bound
  have hclosed : IsClosed (⇑(S.subscheme_lift i).base ⁻¹' C') := by
    rw [← obtained_c]
    exact isClosed_closure.preimage hcont
  have hsub : C ⊆ ⇑(S.subscheme_lift i).base ⁻¹' C' := by
    rw [← generic_pt_in_c]
    refine closure_minimal ?_ hclosed
    intro z hz
    have hz' : z = η := hz
    subst hz'
    rw [Set.mem_preimage, ← obtained_c]
    exact subset_closure rfl
  refine ⟨(S.subscheme_lift i).base c, hsub hc, ?_⟩
  have key : ((S.subscheme_lift i) ≫ (S.tower_subscheme_inclusion i)).base c
      = ((S.tower_subscheme_inclusion (i + 1)) ≫ (S.tower_map_nash_blowing_up_tower i)).base c := by
    rw [S.subscheme_lift_commutes i]
  simpa using key

private theorem closure_in_open_embedding {X₀ X₁ : Scheme.{u}}
    (π : X₁ ⟶ X₀) (V : X₁.Opens)
    (h_map_injective : Topology.IsOpenEmbedding ⇑(V.ι ≫ π).base)
    {x y : ↥X₁} (hx : x ∈ V) (hy : y ∈ V)
    (h : π.base x ∈ closure ({π.base y} : Set ↥X₀)) :
    x ∈ closure ({y} : Set ↥X₁) := by
  have hvx : V.ι.base (⟨x, hx⟩ : ↥V) = x := rfl
  have hvy : V.ι.base (⟨y, hy⟩ : ↥V) = y := rfl
  have h' : (V.ι ≫ π).base (⟨y, hy⟩ : ↥V) ⤳ (V.ι ≫ π).base (⟨x, hx⟩ : ↥V) := by
    rw [base_composition_pointwise V.ι π (⟨x, hx⟩ : ↥V), base_composition_pointwise V.ι π (⟨y, hy⟩ : ↥V), hvx, hvy]
    exact specializes_iff_mem_closure.mpr h
  have hspec : (⟨y, hy⟩ : ↥V) ⤳ (⟨x, hx⟩ : ↥V) := h_map_injective.isInducing.specializes_iff.mp h'
  have hfin := hspec.map V.ι.base.hom.continuous
  rw [hvx, hvy] at hfin
  exact specializes_iff_mem_closure.mp hfin

private theorem lift_to_image_private [AlgebraicGeometry.IsReduced Y]
    (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) (i : ℕ) (hi : i < S.edge_length)
    (C : Set ↥(S.tower_subscheme (i + 1))) (η : ↥(S.tower_subscheme (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.tower_subscheme i)) (eta_bound : IsGenericPoint ((S.subscheme_lift i).base η) C')
    (x : ↥(S.step_three (i + 1)))
    (hx : (S.tower_map_nash_blowing_up_tower i).base x ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i)))
    (hmem : (S.tower_map_nash_blowing_up_tower i).base x ∈ ⇑(S.tower_subscheme_inclusion i).base '' C') :
    x ∈ ⇑(S.tower_subscheme_inclusion (i + 1)).base '' C := by
  have h_poly_eval_bound_3 : IsGenericPoint ((S.tower_subscheme_inclusion (i + 1)).base η) (⇑(S.tower_subscheme_inclusion (i + 1)).base '' C) :=
    ideal_sheaf_smooth_resolution.isClosedEmbedding_generic_point_image (S.base_map_is_closed_embedding (i + 1)) hη
  have is_generic_point_2 : IsGenericPoint ((S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base η))
      (⇑(S.tower_subscheme_inclusion i).base '' C') :=
    ideal_sheaf_smooth_resolution.isClosedEmbedding_generic_point_image (S.base_map_is_closed_embedding i) eta_bound
  have closure_tower_base : closure ({(S.tower_subscheme_inclusion (i + 1)).base η} : Set ↥(S.step_three (i + 1)))
      = ⇑(S.tower_subscheme_inclusion (i + 1)).base '' C := h_poly_eval_bound_3
  have closure_eq_3 : closure ({(S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base η)} : Set ↥(S.step_three i))
      = ⇑(S.tower_subscheme_inclusion i).base '' C' := is_generic_point_2
  have key : (S.tower_subscheme_inclusion i).base ((S.subscheme_lift i).base η)
      = (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base η) := by
    have h : (S.subscheme_lift i ≫ S.tower_subscheme_inclusion i).base η
        = (S.tower_subscheme_inclusion (i + 1) ≫ S.tower_map_nash_blowing_up_tower i).base η := by
      rw [S.subscheme_lift_commutes i]
    simpa using h
  have proper_flat_cover : (S.tower_map_nash_blowing_up_tower i).base x ∈
      closure ({(S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base η)} : Set ↥(S.step_three i)) := by
    rw [← key, closure_eq_3]
    exact hmem
  have hy₀ : (S.tower_map_nash_blowing_up_tower i).base ((S.tower_subscheme_inclusion (i + 1)).base η) ∉
      ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := by
    intro h_c_in_o
    exact hx (closure_minimal (Set.singleton_subset_iff.mpr h_c_in_o)
      ((S.center_ideal_data i).support).2 proper_flat_cover)
  obtain ⟨V, h_eval_3⟩ : ∃ V : (S.step_three (i + 1)).Opens,
      V = (TopologicalSpace.Opens.map (S.tower_map_nash_blowing_up_tower i).base).obj (S.complement_support_opens i) := ⟨_, rfl⟩
  have h_mem_nhds_2 : (V : Set ↥(S.step_three (i + 1))) ⊆
      ⇑(S.tower_map_nash_blowing_up_tower i).base ⁻¹'
        ((S.complement_support_opens i : (S.step_three i).Opens) : Set ↥(S.step_three i)) := by
    rw [h_eval_3]
    intro y hy
    exact hy
  have open_immersion_iso : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ S.tower_map_nash_blowing_up_tower i) :=
    S.open_immersion_from_preimage i hi V h_mem_nhds_2
  have hxV : x ∈ V := by
    rw [h_eval_3]
    exact hx
  have hyV : (S.tower_subscheme_inclusion (i + 1)).base η ∈ V := by
    rw [h_eval_3]
    exact hy₀
  have log_bound := closure_in_open_embedding (S.tower_map_nash_blowing_up_tower i) V
    (V.ι ≫ S.tower_map_nash_blowing_up_tower i).isOpenEmbedding hxV hyV proper_flat_cover
  rw [← closure_tower_base]
  exact log_bound

theorem membership_iff_away_from_support [AlgebraicGeometry.IsReduced Y]
    (S : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)
    (noetherian_threshold_3 : ∀ j ≤ S.edge_length, AlgebraicGeometry.IsNoetherian (S.step_three j)) (i : ℕ) (hi : i < S.edge_length)
    (C : Set ↥(S.tower_subscheme (i + 1))) (η : ↥(S.tower_subscheme (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.tower_subscheme i)) (eta_bound : IsGenericPoint ((S.subscheme_lift i).base η) C')
    (x : ↥(S.step_three (i + 1)))
    (hx : (S.tower_map_nash_blowing_up_tower i).base x ∉ ((S.center_ideal_data i).support : Set ↥(S.step_three i))) :
    ((S.tower_map_nash_blowing_up_tower i).base x ∈ ⇑(S.tower_subscheme_inclusion i).base '' C') ↔ (x ∈ ⇑(S.tower_subscheme_inclusion (i + 1)).base '' C) := by
  constructor
  · intro hmem
    exact lift_to_image_private S i hi C η hη C' eta_bound x hx hmem
  · intro hxC
    exact image_containment_under_transition S i C η hη C' eta_bound x hxC

end nash_blowing_up_data

namespace open_immersion_smooth_transfer

theorem comap_support_image {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData)
    (x : ↥X) (hx : x ∈ ((I.comap f).support : Set ↥X)) :
    f.base x ∈ (I.support : Set ↥Z) := by
  rw [ideal_sheaf_smooth_resolution.comap_support_equals_preimage] at hx
  exact hx

def vanishing_ideal_functor : ideal_sheaf_data_for_all_schemes.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

private theorem preimage_eq_on_agreement {W : Scheme.{u}} {Z₁ Z₂ : TopologicalSpace.Closeds ↥W}
    {U : W.Opens} (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    {A : Type u} (g : A → ↥W) (hg : ∀ a, g a ∈ (U : Set ↥W)) :
    g ⁻¹' (Z₁ : Set ↥W) = g ⁻¹' (Z₂ : Set ↥W) := by
  ext a
  constructor
  · intro ha
    have h2 : g a ∈ (Z₁ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [h] at h2
    exact h2.1
  · intro ha
    have h2 : g a ∈ (Z₂ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [← h] at h2
    exact h2.1

private theorem vanishing_ideal_local_agreement {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens)
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    (V : W.affineOpens) (hV : (V.1 : Set ↥W) ⊆ (U : Set ↥W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z₁).ideal V
      = (Scheme.IdealSheafData.vanishingIdeal Z₂).ideal V := by
  have hg : ∀ a, (V.2.fromSpec).base a ∈ (U : Set ↥W) := by
    intro a
    have ha : (V.2.fromSpec).base a ∈ (V.1 : Set ↥W) := by
      rw [← IsAffineOpen.range_fromSpec V.2]
      exact Set.mem_range_self a
    exact hV ha
  exact congrArg PrimeSpectrum.vanishingIdeal
    (preimage_eq_on_agreement h (fun a => (V.2.fromSpec).base a) hg)

theorem vanishing_ideal_stalk_agreement {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens) (x : ↥W) (hx : x ∈ (U : Set ↥W))
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W)) :
    ideal_sheaf_agree_at_point (Scheme.IdealSheafData.vanishingIdeal Z₁)
      (Scheme.IdealSheafData.vanishingIdeal Z₂) x := by
  refine (ideal_sheaf_agree_at_point_iff _ _ _).mpr ⟨U, hx, ?_⟩
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  refine congrArg _ ?_
  refine vanishing_ideal_local_agreement Z₁ Z₂ U h _ ?_
  intro y hy
  obtain ⟨z, -, rfl⟩ := hy
  exact z.2

private theorem comap_trivial_ideal_product {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (P Q : Ideal B) (hP : Ideal.comap φ P = ⊤) :
    Ideal.comap φ Q = Ideal.comap φ (P * Q) := by
  have h1 : (1 : A) ∈ Ideal.comap φ P := by
    rw [hP]
    exact Submodule.mem_top
  have h2 : φ (1 : A) ∈ P := Ideal.mem_comap.mp h1
  rw [map_one] at h2
  have p_ne_top : P = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
    simpa using Ideal.mul_mem_left P x h2
  rw [p_ne_top, ← Ideal.one_eq_top, one_mul]

theorem comap_restrict_product {X Z : Scheme.{u}} (f : X ⟶ Z) (U : X.Opens)
    (I J : X.IdealSheafData) (K : Z.IdealSheafData)
    (hmul : I * J = K.comap f) (hI : I.comap U.ι = ⊤) :
    J.comap U.ι = K.comap (U.ι ≫ f) := by
  have hcomp : K.comap (U.ι ≫ f) = (K.comap f).comap U.ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hcomp, ← hmul]
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J U.ι V,
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I * J) U.ι V]
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  refine comap_trivial_ideal_product _ _ _ ?_
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I U.ι V, hI]
  simp

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]

omit [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] in
theorem stratified_cover_pieces_noetherian (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) :
    ∀ i ≤ (D.extend_data_with_ambient A).edge_length,
      AlgebraicGeometry.IsNoetherian ((D.extend_data_with_ambient A).step_three i) :=
  fun i hi => (D.extend_data_with_ambient A).noetherian_at_index i hi

private theorem boundary_support_avoids_open_set (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (A : smooth_ideal_sheaf_data_family.{u}) :
    ∀ (i : ℕ), i ≤ (D.extend_data_with_ambient A).edge_length →
      ∀ E : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term i).IdealSheafData,
        E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).boundary i →
        ∀ x : ↥((D.extend_data_with_ambient A).step_three i),
          x ∈ (E.support : Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term i)) →
          ¬ (D.extend_data_with_ambient A).generic_point_condition_nash_blowing_up_tower i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x hx nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      rw [(embed_ideal_data k Y indexed_family_pullback_along_sigma D A).boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      have hilt : i < (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).length := hi
      rw [(embed_ideal_data k Y indexed_family_pullback_along_sigma D A).tower_exceptional_list_recurrence i hilt, List.mem_append] at hE
      have h_psi_prop_2 := ((D.extend_data_with_ambient A).membership_succ_iff i x).mp nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      rcases hE with hE | hE
      · obtain ⟨E', h_k_exists_2, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_step i)).support :
            Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (ideal_sheaf_smooth_resolution.comap_ideal_le_ideal_sheaf_map
              ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_step i)
              ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).center i) E') hx
        have pair_in_set : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_step i).base x ∈
            (E'.support : Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term i)) :=
          comap_support_image ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_step i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' h_k_exists_2 _ pair_in_set h_psi_prop_2.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [(embed_ideal_data k Y indexed_family_pullback_along_sigma D A).next_ideal_eq_comap i] at hx
        have pair_in_set : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_step i).base x ∈
            (((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).center i).support :
              Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term i)) :=
          comap_support_image ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_step i)
            ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).center i) x hx
        exact h_psi_prop_2.1 pair_in_set

theorem boundary_support_avoids_open_set_explicit (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u})
    (i : ℕ) (hi : i ≤ (D.extend_data_with_ambient A).edge_length)
    (E : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term i).IdealSheafData)
    (hE : E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).boundary i)
    (x : ↥((D.extend_data_with_ambient A).step_three i))
    (hx : x ∈ (E.support : Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term i))) :
    ¬ (D.extend_data_with_ambient A).generic_point_condition_nash_blowing_up_tower i x :=
  boundary_support_avoids_open_set D A i hi E hE x hx

private theorem ker_of_equal_morphisms {A B : Scheme.{u}} {f g : A ⟶ B}
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiCompact g] (h : f = g) :
    AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g := by
  subst h
  rfl

private theorem ker_comap_iso {W B X : Scheme.{u}} (j : W ⟶ B) (e : X ≅ B)
    [AlgebraicGeometry.QuasiCompact j] [AlgebraicGeometry.QuasiCompact (j ≫ e.inv)] :
    (AlgebraicGeometry.Scheme.Hom.ker j).comap e.hom
      = AlgebraicGeometry.Scheme.Hom.ker (j ≫ e.inv) := by
  have h2 : (j ≫ e.inv) ≫ e.hom = j := by simp
  have : AlgebraicGeometry.QuasiCompact ((j ≫ e.inv) ≫ e.hom) := by
    rw [h2]
    infer_instance
  have h3 : AlgebraicGeometry.Scheme.Hom.ker j
      = AlgebraicGeometry.Scheme.Hom.ker ((j ≫ e.inv) ≫ e.hom) := ker_of_equal_morphisms h2.symm
  rw [h3]
  exact ideal_sheaf_smooth_resolution.ker_comap_of_open_immersion (j ≫ e.inv) e.hom

private theorem ker_is_radical_on_reduced {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    have delta_bound_hypothesis : (RingHom.ker
        (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1))).IsRadical := by
      rw [RingHom.ker_eq_comap_bot]
      exact Ideal.isRadical_bot.comap _
    exact le_trans (Ideal.radical_mono h1) delta_bound_hypothesis
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

private theorem radical_of_kernel_ideal_on_reduced {Z W : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (I : Z.IdealSheafData) (f : W ⟶ Z)
    (h : I = AlgebraicGeometry.Scheme.Hom.ker f) : I.radical = I := by
  subst h
  exact ker_is_radical_on_reduced f

theorem ideal_zero_is_vanishing_of_closed_range [AlgebraicGeometry.IsReduced Y]
    (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u})
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed (Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base)) :
    (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal 0 =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ :
          TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three 0)) := by
  have hB : (D.extend_data_with_ambient A).tower_ideal_seq 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero.inv) :=
    nash_blowing_up_data.tower_ideal_seq_zero (D.extend_data_with_ambient A)
  have hA : (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero.inv) := by
    rw [tower_resolution_data.derivation_closed_ideal_is_zero, ideal_sheaf_smooth_resolution.blowup_sequence.tower_iso_zero_at_zero]
    exact ker_comap_iso D.emb (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero
  have hsupp : (⟨Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ :
      TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three 0))
      = ((D.extend_data_with_ambient A).tower_ideal_seq 0).support :=
    TopologicalSpace.Closeds.ext
      (Scheme.IdealSheafData.range_subschemeι ((D.extend_data_with_ambient A).tower_ideal_seq 0))
  have delta_bound_hypothesis : ((D.extend_data_with_ambient A).tower_ideal_seq 0).radical = (D.extend_data_with_ambient A).tower_ideal_seq 0 :=
    radical_of_kernel_ideal_on_reduced ((D.extend_data_with_ambient A).tower_ideal_seq 0)
      (D.emb ≫ (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero.inv) hB
  have key : Scheme.IdealSheafData.vanishingIdeal
      (⟨Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ :
        TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three 0))
      = (D.extend_data_with_ambient A).tower_ideal_seq 0 := by
    rw [hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
    exact delta_bound_hypothesis
  exact hA.trans (hB.symm.trans key.symm)

def generic_point_condition_open_immersion_smooth_transfer (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) (i : ℕ) : Prop :=
  ∀ C ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme i),
  ∀ ξ : ↥((D.extend_data_with_ambient A).tower_subscheme i), IsGenericPoint ξ C →
  ∀ hC : IsClosed (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C),
    ideal_sheaf_agree_at_point ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C, hC⟩ :
            TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three i)))
        (((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base ξ) ∧
      ideal_sheaf_order ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i)
        (((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base ξ) = 1

private theorem specialization_trivial_if_stalk_is_field {X : Scheme.{u}} (x : ↥X)
    (subfield_membership_2 : IsField ↑(X.presheaf.stalk x)) (y : ↥X) (hy : y ⤳ x) : y = x := by
  have hrange : Set.range ⇑(X.fromSpecStalk x).base = {z : ↥X | z ⤳ x} := by
    rw [AlgebraicGeometry.Scheme.range_fromSpecStalk]
  have hy' : y ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact hy
  have hx' : x ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact specializes_refl x
  obtain ⟨a, ha⟩ := hy'
  obtain ⟨b, hb⟩ := hx'
  have hab : a = b := by
    let : Field ↑(X.presheaf.stalk x) := subfield_membership_2.toField
    have key : ∀ p q : PrimeSpectrum ↑(X.presheaf.stalk x), p = q := fun p q =>
      Subsingleton.elim p q
    exact key a b
  exact ha.symm.trans ((congrArg (fun t => (X.fromSpecStalk x).base t) hab).trans hb)

private theorem singleton_closure_is_irreducible_component {X : Scheme.{u}} (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) :
    closure ({x} : Set ↥X) ∈ irreducibleComponents ↥X := by
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro S hS hsub
  obtain ⟨y, hy⟩ := QuasiSober.sober hS.closure isClosed_closure
  have hy2 : closure ({y} : Set ↥X) = closure S := hy
  have hxS : x ∈ closure S := subset_closure (hsub (subset_closure rfl))
  have hyx : y = x := by
    refine h y (specializes_iff_mem_closure.mpr ?_)
    rw [hy2]
    exact hxS
  rw [hyx] at hy2
  rw [hy2]
  exact subset_closure

private theorem specialization_preserved_under_iso {X B : Scheme.{u}} (e : X ≅ B) (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) (w : ↥B) (hw : w ⤳ e.hom.base x) :
    w = e.hom.base x := by
  have hcont : Continuous ⇑e.inv.base := e.inv.base.hom.continuous
  have h1 : e.inv.base w ⤳ e.inv.base (e.hom.base x) := hw.map hcont
  have h2 : e.inv.base (e.hom.base x) = x := by
    rw [← base_composition_pointwise e.hom e.inv x, e.hom_inv_id]
    simp
  rw [h2] at h1
  have h3 := h _ h1
  have h4 : e.hom.base (e.inv.base w) = w := by
    rw [← base_composition_pointwise e.inv e.hom w, e.inv_hom_id]
    simp
  rw [← h4, h3]

private theorem stalk_at_generic_point_not_field {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u})
    (ξ : ↥((D.extend_data_with_ambient A).tower_subscheme 0)) :
    ¬ IsField ↑(((D.extend_data_with_ambient A).step_three 0).presheaf.stalk
      (((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ξ)) := by
  intro subfield_membership_2
  have hB : (D.extend_data_with_ambient A).tower_ideal_seq 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero.inv) :=
    nash_blowing_up_data.tower_ideal_seq_zero (D.extend_data_with_ambient A)
  have hcomap : (AlgebraicGeometry.Scheme.Hom.ker D.emb).comap
        (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero.inv) :=
    ker_comap_iso D.emb (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero
  have in_ideal_support : ((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ξ ∈
      ((((D.extend_data_with_ambient A).tower_ideal_seq 0).support) : Set ↥((D.extend_data_with_ambient A).step_three 0)) := by
    rw [← Scheme.IdealSheafData.range_subschemeι ((D.extend_data_with_ambient A).tower_ideal_seq 0)]
    exact ⟨ξ, rfl⟩
  have hz : (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero.hom.base
        (((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ξ)
      ∈ ((AlgebraicGeometry.Scheme.Hom.ker D.emb).support : Set ↥D.ambient_affine_space) := by
    refine comap_support_image (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero.hom
      (AlgebraicGeometry.Scheme.Hom.ker D.emb) _ ?_
    rw [hcomap, ← hB]
    exact in_ideal_support
  have h_y_tower : ∀ y, y ⤳ ((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ξ
      → y = ((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ξ :=
    fun y hy => specialization_trivial_if_stalk_is_field _ subfield_membership_2 y hy
  have hcomp := singleton_closure_is_irreducible_component
    ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero.hom.base (((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ξ))
    (specialization_preserved_under_iso (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).isoZero
      (((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ξ) h_y_tower)
  exact D.gen_preservation_2 _ hcomp
    (closure_minimal (Set.singleton_subset_iff.mpr hz)
      (AlgebraicGeometry.Scheme.Hom.ker D.emb).support.2)

private theorem generic_point_condition_base_case {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) :
    generic_point_condition_open_immersion_smooth_transfer D A 0 := by
  classical
  intro C hC ξ hξ h_is_closed_9
  have : AlgebraicGeometry.IsLocallyNoetherian ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term 0) :=
    ((D.extend_data_with_ambient A).noetherian_at_index 0 (Nat.zero_le _)).toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace ↥((D.extend_data_with_ambient A).tower_subscheme 0) :=
    (D.extend_data_with_ambient A).stage_scheme_is_noetherian (stratified_cover_pieces_noetherian D A) 0
      (Nat.zero_le _)
  have h_next_component := (D.extend_data_with_ambient A).base_map_is_closed_embedding 0
  have h_closed_range : IsClosed (Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base) := h_next_component.isClosed_range
  have h_ideal_vanishing := ideal_zero_is_vanishing_of_closed_range D A h_closed_range
  set bad_set_complement : Set ↥((D.extend_data_with_ambient A).step_three 0) :=
    ⋃ C'' ∈ (irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme 0) \ {C}),
      ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base '' C'' with h_axiom_witness
  have hfin : (irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme 0) \ {C}).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
  have is_closed_proof : IsClosed bad_set_complement := by
    rw [h_axiom_witness]
    exact hfin.isClosed_biUnion (fun C'' hC'' =>
      h_next_component.isClosedMap _ (isClosed_of_mem_irreducibleComponents C'' hC''.1))
  have hxU : ((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ξ ∈ bad_set_complementᶜ := by
    intro hmem
    rw [h_axiom_witness] at hmem
    obtain ⟨C'', witness_pair, hxim⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨z, hz_witness, hz⟩ := hxim
    have h_z_comp_eq_x : z = ξ := h_next_component.injective hz
    subst h_z_comp_eq_x
    have hsub : C ⊆ C'' := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hz_witness)
        (isClosed_of_mem_irreducibleComponents C'' witness_pair.1)
    exact witness_pair.2 (subset_antisymm (hC.2 witness_pair.1.1 hsub) hsub)
  have h_encard_union_bound : (Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base) ∩ bad_set_complementᶜ
      = (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base '' C) ∩ bad_set_complementᶜ := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      by_cases hz : z ∈ C
      · exact ⟨z, hz, rfl⟩
      · refine absurd ?_ hy
        rw [h_axiom_witness]
        refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩
          ⟨z, mem_irreducibleComponent, rfl⟩
        intro h
        exact hz (h ▸ mem_irreducibleComponent)
    · rintro ⟨⟨z, hzC, rfl⟩, hy⟩
      exact ⟨⟨z, rfl⟩, hy⟩
  have hgen : IsGenericPoint (((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ξ)
      (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base '' C) :=
    ideal_sheaf_smooth_resolution.isClosedEmbedding_generic_point_image h_next_component hξ
  have hmax : Maximal (fun s => IsIrreducible s ∧
      s ⊆ (Set.range ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base))
      (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base '' C) := by
    constructor
    · exact ⟨hC.1.image _ h_next_component.continuous.continuousOn, Set.image_subset_range _ _⟩
    · rintro b ⟨h_witness_11, commutator_in_r⟩ hsub y hy
      have hpre : IsIrreducible (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ⁻¹' b) :=
        ideal_sheaf_smooth_resolution.isEmbedding_preimage_irreducible h_next_component.isEmbedding h_witness_11 commutator_in_r
      have h_c_subset_support : C ⊆ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion 0).base ⁻¹' b :=
        fun z hz => hsub ⟨z, hz, rfl⟩
      have hle := hC.2 hpre h_c_subset_support
      obtain ⟨z, rfl⟩ := commutator_in_r hy
      exact ⟨z, hle hy, rfl⟩
  have subfield_membership_2 := stalk_at_generic_point_not_field D A ξ
  refine ⟨?_, ?_⟩
  · rw [h_ideal_vanishing]
    exact vanishing_ideal_stalk_agreement _ _ ⟨bad_set_complementᶜ, is_closed_proof.isOpen_compl⟩ _ hxU h_encard_union_bound
  · rw [h_ideal_vanishing]
    exact ideal_sheaf_smooth_resolution.multiplicity_vanishing_ideal_one_at_generic_point_not_field _ _ _ hmax hgen subfield_membership_2

private theorem generic_point_condition_inductive_step {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u})
    (i : ℕ) (hi : i + 1 ≤ (D.extend_data_with_ambient A).edge_length) (ih : generic_point_condition_open_immersion_smooth_transfer D A i) :
    generic_point_condition_open_immersion_smooth_transfer D A (i + 1) := by
  classical
  intro C hC η h_sober_point h_is_closed_9
  have hN := stratified_cover_pieces_noetherian D A
  have hi' : i < (D.extend_data_with_ambient A).edge_length := Nat.lt_of_succ_le hi
  have hilt : i < (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).length := hi'
  obtain ⟨C', h_cover_15, eta_bound, hfr⟩ :=
    (D.extend_data_with_ambient A).irreducible_component_maps_outside_bad_locus hN i hi' C hC η h_sober_point
  have h_is_closed_image : IsClosed (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C') :=
    ((D.extend_data_with_ambient A).base_map_is_closed_embedding i).isClosedMap _
      (isClosed_of_mem_irreducibleComponents C' h_cover_15)
  obtain ⟨h_sum_le_tower, add_order_eq_n_2⟩ := ih C' h_cover_15 _ eta_bound h_is_closed_image
  obtain ⟨V, hxV, prime_spec⟩ := (ideal_sheaf_agree_at_point_iff _ _ _).mp h_sum_le_tower
  obtain ⟨V', hV'⟩ : ∃ V' : ((D.extend_data_with_ambient A).step_three i).Opens, V' = V := ⟨V, rfl⟩
  have v_le_bound_expr : ((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base (((D.extend_data_with_ambient A).subscheme_lift i).base η)
      = ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base (((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η) := by
    have h : ((D.extend_data_with_ambient A).subscheme_lift i ≫ (D.extend_data_with_ambient A).tower_subscheme_inclusion i).base η
        = ((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1) ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base η := by
      rw [(D.extend_data_with_ambient A).subscheme_lift_commutes i]
    simpa using h
  have hnot :=
    (D.extend_data_with_ambient A).generic_point_image_outside_support i C' h_cover_15 hfr _ eta_bound
  have h_x_in_set : ((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base (((D.extend_data_with_ambient A).subscheme_lift i).base η)
      ∈ V' := by
    rw [hV']; exact hxV
  have comap_ideal : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i).comap V'.ι
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C', h_is_closed_image⟩ :
            TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three i))).comap V'.ι := by
    rw [hV']; exact prime_spec
  obtain ⟨U, submatrix_def⟩ : ∃ U : ((D.extend_data_with_ambient A).step_three (i + 1)).Opens,
      U = (TopologicalSpace.Opens.map ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base).obj
        (V' ⊓ (D.extend_data_with_ambient A).complement_support_opens i) := ⟨_, rfl⟩
  have h_mem_set_3 : (U : Set ↥((D.extend_data_with_ambient A).step_three (i + 1))) ⊆
      ⇑((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base ⁻¹'
        (((D.extend_data_with_ambient A).complement_support_opens i : ((D.extend_data_with_ambient A).step_three i).Opens) :
          Set ↥((D.extend_data_with_ambient A).step_three i)) := by
    rw [submatrix_def]
    intro y hy
    exact hy.2
  have param_in_u : ∀ y : ↥U, ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base (U.ι.base y) ∉
      (((D.extend_data_with_ambient A).center_ideal_data i).support :
        Set ↥((D.extend_data_with_ambient A).step_three i)) := by
    intro y
    exact h_mem_set_3 y.2
  have hxU : ((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η ∈ U := by
    rw [submatrix_def]
    have h1 : ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base
        (((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η) ∈ V' := by
      rw [← v_le_bound_expr]; exact h_x_in_set
    have h2 : ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base
        (((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η)
        ∈ (D.extend_data_with_ambient A).complement_support_opens i := by
      rw [← v_le_bound_expr]; exact hnot
    exact ⟨h1, h2⟩
  have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) :=
    nash_blowing_up_data.open_immersion_from_preimage (D.extend_data_with_ambient A) i hi' U h_mem_set_3
  have h_extra_49 : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).next_ideal_sheaf_data i).comap U.ι = ⊤ := by
    refine ideal_sheaf_smooth_resolution.ideal_sheaf_comap_disjoint_support_is_top _ _ ?_
    rw [Set.disjoint_left]
    intro y hy hmem
    rw [(embed_ideal_data k Y indexed_family_pullback_along_sigma D A).next_ideal_eq_comap i] at hmem
    exact absurd (comap_support_image
      ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_step i) _ y hmem) (h_mem_set_3 hy)
  have left_kernel_of_one_minus_eps : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal (i + 1)).comap U.ι
      = ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i).comap
          (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) :=
    comap_restrict_product _ U _ _ _
      ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).tower_index_bound i hilt) h_extra_49
  have hle : U ≤ (TopologicalSpace.Opens.map ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base).obj V' := by
    rw [submatrix_def]
    intro y hy
    exact hy.1
  have ideal_comap_pullback : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i).comap
        (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i)
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C', h_is_closed_image⟩ :
            TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three i))).comap
          (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_on_smaller_open
      ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) V' U hle _ _ comap_ideal
  have hLHS : (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C', h_is_closed_image⟩ :
          TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three i))).comap
        (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i)
      = Scheme.IdealSheafData.vanishingIdeal
          (ideal_sheaf_smooth_resolution.comap_closed_subset U.ι
            (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base '' C, h_is_closed_9⟩ :
              TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three (i + 1)))) := by
    refine ideal_sheaf_smooth_resolution.vanishing_ideal_comap_preimage_closed
      (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) _ _ ?_
    ext y
    have hcb := base_composition_pointwise U.ι ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) y
    have hiff := nash_blowing_up_data.membership_iff_away_from_support
      (D.extend_data_with_ambient A) hN i hi' C η h_sober_point C' eta_bound (U.ι.base y) (param_in_u y)
    constructor
    · intro hy
      have hy1 : U.ι.base y ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base '' C := hy
      have hy2 : ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base (U.ι.base y)
          ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C' := hiff.mpr hy1
      have h_recursion_snd : (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base y
          ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C' := by
        rw [hcb]; exact hy2
      exact h_recursion_snd
    · intro hy
      have hy1 : (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base y
          ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C' := hy
      have hy2 : ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base (U.ι.base y)
          ∈ ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C' := by
        rw [← hcb]; exact hy1
      exact hiff.mp hy2
  refine ⟨(ideal_sheaf_agree_at_point_iff _ _ _).mpr ⟨U, hxU, ?_⟩, ?_⟩
  · exact left_kernel_of_one_minus_eps.trans (ideal_comap_pullback.trans (hLHS.trans
      (ideal_sheaf_smooth_resolution.vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution U.ι
        (⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base '' C, h_is_closed_9⟩ :
          TopologicalSpace.Closeds ↥((D.extend_data_with_ambient A).step_three (i + 1)))).symm))
  · have e1 := ideal_sheaf_smooth_resolution.ideal_sheaf_comap_open_immersion U.ι
      ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal (i + 1))
      (⟨((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η, hxU⟩ : ↥U)
    have e2 := ideal_sheaf_smooth_resolution.ideal_sheaf_comap_open_immersion
      (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i) ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i)
      (⟨((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η, hxU⟩ : ↥U)
    have h_phi_p : (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base
        (⟨((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η, hxU⟩ : ↥U)
        = ((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base (((D.extend_data_with_ambient A).subscheme_lift i).base η) := by
      rw [base_composition_pointwise U.ι ((D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i)
        (⟨((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η, hxU⟩ : ↥U)]
      exact v_le_bound_expr.symm
    calc ideal_sheaf_smooth_resolution.ideal_sheaf_order ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal (i + 1))
          (((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η)
        = ideal_sheaf_smooth_resolution.ideal_sheaf_order (((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal (i + 1)).comap U.ι)
            (⟨((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η, hxU⟩ : ↥U) := e1.symm
      _ = ideal_sheaf_smooth_resolution.ideal_sheaf_order (((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i).comap
            (U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i))
            (⟨((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η, hxU⟩ : ↥U) := by rw [left_kernel_of_one_minus_eps]
      _ = ideal_sheaf_smooth_resolution.ideal_sheaf_order ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i)
            ((U.ι ≫ (D.extend_data_with_ambient A).tower_map_nash_blowing_up_tower i).base
              (⟨((D.extend_data_with_ambient A).tower_subscheme_inclusion (i + 1)).base η, hxU⟩ : ↥U)) := e2
      _ = ideal_sheaf_smooth_resolution.ideal_sheaf_order ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i)
            (((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base
              (((D.extend_data_with_ambient A).subscheme_lift i).base η)) := by rw [h_phi_p]
      _ = 1 := add_order_eq_n_2

private theorem generic_point_condition_all_stages {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) :
    ∀ i : ℕ, i ≤ (D.extend_data_with_ambient A).edge_length → generic_point_condition_open_immersion_smooth_transfer D A i := by
  intro i
  induction i with
  | zero => intro _; exact generic_point_condition_base_case D A
  | succ i ih => intro hi; exact generic_point_condition_inductive_step D A i hi (ih (Nat.le_of_succ_le hi))

theorem stratification_index_valid [AlgebraicGeometry.IsReduced Y] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma)
    (A : smooth_ideal_sheaf_data_family.{u}) (i : ℕ) (hi : i ≤ (D.extend_data_with_ambient A).edge_length) :
    generic_point_condition_open_immersion_smooth_transfer D A i :=
  generic_point_condition_all_stages D A i hi

theorem stratum_is_noetherian (A : smooth_ideal_sheaf_data_family.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
      [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (i : ℕ),
      i ≤ (D.extend_data_with_ambient A).edge_length →
        TopologicalSpace.NoetherianSpace ↥((D.extend_data_with_ambient A).tower_subscheme i) := by
  intro k _ _ Y _ _ indexed_family_pullback_along_sigma _ _ D i hi
  exact (D.extend_data_with_ambient A).stage_scheme_is_noetherian (stratified_cover_pieces_noetherian D A) i hi

theorem stratum_is_closed_embedding (A : smooth_ideal_sheaf_data_family.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
      [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (i : ℕ),
      i ≤ (D.extend_data_with_ambient A).edge_length →
        Topology.IsClosedEmbedding ⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base := by
  intro k _ _ Y _ _ indexed_family_pullback_along_sigma _ _ D i _
  exact (D.extend_data_with_ambient A).base_map_is_closed_embedding i

theorem generic_point_not_in_boundary_support (A : smooth_ideal_sheaf_data_family.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
      [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (i : ℕ),
      i ≤ (D.extend_data_with_ambient A).edge_length →
      ∀ C ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme i),
      ∀ ξ : ↥((D.extend_data_with_ambient A).tower_subscheme i), IsGenericPoint ξ C →
      ∀ E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).boundary i,
        ((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base ξ ∉
          (E.support : Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term i)) := by
  intro k _ _ Y _ _ indexed_family_pullback_along_sigma _ _ D i hi C hC ξ hξ E hE hx
  exact boundary_support_avoids_open_set_explicit D A i hi E hE _ hx
    (nash_blowing_up_data.generic_point_in_predicate (D.extend_data_with_ambient A)
      (stratified_cover_pieces_noetherian D A) i hi C hC ξ hξ)

theorem ideal_valuation_at_generic_point (A : smooth_ideal_sheaf_data_family.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
      [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (i : ℕ),
      i ≤ (D.extend_data_with_ambient A).edge_length →
      ∀ C ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme i),
      ∀ ξ : ↥((D.extend_data_with_ambient A).tower_subscheme i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C),
        ideal_sheaf_agree_at_point ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i)
            (vanishing_ideal_functor ((D.extend_data_with_ambient A).step_three i)
              ⟨⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C, hC⟩)
            (((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base ξ) ∧
          ideal_sheaf_order ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).ideal i)
            (((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base ξ) = 1 := by
  intro k _ _ Y _ _ indexed_family_pullback_along_sigma _ _ D i hi C hC ξ hξ h_is_closed_9
  exact stratification_index_valid D A i hi C hC ξ hξ h_is_closed_9

theorem filtration_property_holds (A : smooth_ideal_sheaf_data_family.{u}) :
    stratification_admissibility_conditions vanishing_ideal_functor A :=
  { stage_scheme_is_noetherian := stratum_is_noetherian A
    base_map_is_closed_embedding := stratum_is_closed_embedding A
    admissibility := generic_point_not_in_boundary_support A
    stratification_admissibility := ideal_valuation_at_generic_point A }

theorem component_not_contained_in_boundary_support [AlgebraicGeometry.IsReduced Y]
    (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) (i : ℕ) (hi : i ≤ (D.extend_data_with_ambient A).edge_length)
    (C : Set ↥((D.extend_data_with_ambient A).tower_subscheme i))
    (hC : C ∈ irreducibleComponents ↥((D.extend_data_with_ambient A).tower_subscheme i))
    (E : ((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term i).IdealSheafData)
    (hE : E ∈ (embed_ideal_data k Y indexed_family_pullback_along_sigma D A).boundary i) :
    ¬ (⇑((D.extend_data_with_ambient A).tower_subscheme_inclusion i).base '' C ⊆
        (E.support : Set ↥((embed_ideal_data k Y indexed_family_pullback_along_sigma D A).blowup_sequence_term i))) := by
  intro hsub
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  exact generic_point_not_in_boundary_support A k Y indexed_family_pullback_along_sigma D i hi C hC ξ hξ E hE
    (hsub ⟨ξ, hξ.mem, rfl⟩)

end open_immersion_smooth_transfer

end ideal_sheaf_smooth_resolution

end
