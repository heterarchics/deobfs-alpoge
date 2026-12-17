import Background.smooth_resolution_schemes
import Proofs.tensor_decomposition_cover

noncomputable section

open CategoryTheory AlgebraicGeometry ideal_sheaf_smooth_resolution

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

theorem iterated_kernel_preserves_property_iterated_kernel_chain : exists_smooth_quasi_compact_integral_scheme := by
  obtain ⟨R, hR, -, -⟩ := holds_ideal_sheaf_smooth_resolution_4.{0}
  exact ⟨R, hR⟩

namespace invertible_ideal_sheaf

def invertible_ideal_sheaf_locally_principal {X : Scheme.{0}} (Q : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧ ∃ g : Γ(X, V.1), Q.ideal V = Ideal.span {g}

theorem exists_affine_open_containing_point_in_open {X : Scheme.{0}} {x : X} {O : X.Opens} (hx : x ∈ O) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧ W.1 ≤ O := by
  obtain ⟨U, hU, hxU, h_formally_rational_2⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hx
  exact ⟨⟨U, hU⟩, hxU, h_formally_rational_2⟩

theorem ideal_sheaf_restrict_generator {X : Scheme.{0}} (Q : X.IdealSheafData) {V W : X.affineOpens}
    (h : W.1 ≤ V.1) {g : Γ(X, V.1)} (hg : Q.ideal V = Ideal.span {g}) :
    ∃ g' : Γ(X, W.1), Q.ideal W = Ideal.span {g'} := by
  have e := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict Q (𝟙 X) V W h
  rw [Scheme.IdealSheafData.comap_id, hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨_, e⟩

theorem top_ideal_sheaf_data_is_invertible (X : Scheme.{0}) : invertible_ideal_sheaf_locally_principal (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨V, hV⟩ := Scheme.exists_affine_open_containing_point_v2 x
  exact ⟨V, hV, 1, by rw [Ideal.span_singleton_one, Scheme.IdealSheafData.ideal_top]; rfl⟩

theorem locally_principal_implies_invertible {X : Scheme.{0}} {Q : X.IdealSheafData}
    (h : locally_principal_ideal Q) : invertible_ideal_sheaf_locally_principal Q := by
  intro x
  obtain ⟨U, f, hx, -, hf⟩ := h x
  exact ⟨U, hx, f, hf⟩

theorem invertible_ideal_sheaf_locally_principal.mul {X : Scheme.{0}} {Q R : X.IdealSheafData} (hQ : invertible_ideal_sheaf_locally_principal Q)
    (hR : invertible_ideal_sheaf_locally_principal R) : invertible_ideal_sheaf_locally_principal (Q * R) := by
  intro x
  obtain ⟨V₁, hx₁, g₁, h₁⟩ := hQ x
  obtain ⟨V₂, hx₂, g₂, h₂⟩ := hR x
  obtain ⟨W, hxW, hW⟩ := exists_affine_open_containing_point_in_open (show x ∈ V₁.1 ⊓ V₂.1 from ⟨hx₁, hx₂⟩)
  obtain ⟨a, ha⟩ := ideal_sheaf_restrict_generator Q (hW.trans inf_le_left) h₁
  obtain ⟨b, hb⟩ := ideal_sheaf_restrict_generator R (hW.trans inf_le_right) h₂
  refine ⟨W, hxW, a * b, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ha, hb,
    Ideal.span_singleton_mul_span_singleton]

theorem invertible_ideal_sheaf_locally_principal.reindex_T {X Y : Scheme.{0}} {Q : Y.IdealSheafData} (hQ : invertible_ideal_sheaf_locally_principal Q)
    (f : X ⟶ Y) : invertible_ideal_sheaf_locally_principal (Q.comap f) := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ (f x)
  obtain ⟨W, hxW, hW⟩ := exists_affine_open_containing_point_in_open (show x ∈ f ⁻¹ᵁ V.1 from hxV)
  have e := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict Q f V W hW
  rw [hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨W, hxW, _, e⟩

theorem invertible_nonzero_implies_locally_principal {X : Scheme.{0}} [IsReduced X] {Q : X.IdealSheafData}
    (hQ : invertible_ideal_sheaf_locally_principal Q) (hnz : gen_generic_preservation Q) : locally_principal_ideal Q := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ x
  refine ⟨V, g, hxV, ?_, hg⟩
  have key : ∀ h : Γ(X, V.1), h * g = 0 → h = 0 := by
    intro h hh
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    by_contra kernel_nonzero
    obtain ⟨y, hy⟩ : ∃ y, y ∈ X.basicOpen h := by
      by_contra hc
      apply kernel_nonzero
      ext z
      exact ⟨fun hz => (hc ⟨z, hz⟩).elim, fun hz => hz.elim⟩
    have hsub : ((X.basicOpen h : X.Opens) : Set X) ⊆ (Q.support : Set X) := by
      intro z hz
      have hzV : z ∈ V.1 := X.basicOpen_le h hz
      rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hzV, hg,
        Scheme.mem_zeroLocus_iff]
      intro f hf hzf
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [Scheme.basicOpen_mul] at hzf
      have h1 : z ∈ X.basicOpen (h * g) := by
        rw [Scheme.basicOpen_mul]
        exact ⟨hz, hzf.2⟩
      rw [hh, Scheme.basicOpen_zero] at h1
      exact h1
    have hC := irreducibleComponent_mem_irreducibleComponents y
    apply hnz _ hC
    intro c hc
    by_contra mat_vec_eq_delta
    obtain ⟨z, -, h_xj_in_o, h_eventually_eq_2⟩ := hC.1.isPreirreducible _ _ (X.basicOpen h).isOpen
      (Q.support.isClosed.isOpen_compl) ⟨y, mem_irreducibleComponent, hy⟩ ⟨c, hc, mat_vec_eq_delta⟩
    exact h_eventually_eq_2 (hsub h_xj_in_o)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun h hh => key h (by rw [mul_comm]; exact hh), key⟩

theorem support_of_something_subset_union {X X₁ : Scheme.{0}} [IsNoetherian X₁] (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    π ⁻¹' (D.support : Set X) ⊆
      ((ideal_sheaf_data_ker_of_morphism π Z D).support : Set X₁) ∪ ((Z.comap π).support : Set X₁) := by
  intro y hy
  by_cases poly_arg_vanishes : y ∈ (Z.comap π).support
  · exact Or.inr poly_arg_vanishes
  · left
    have hyU : y ∈ complement_support_open π Z := by
      rw [← SetLike.mem_coe, complement_support_open_as_set]
      exact poly_arg_vanishes
    have h1 : (⟨y, hyU⟩ : (complement_support_open π Z).toScheme) ∈
        ((D.comap π).comap (complement_support_open π Z).ι).support := by
      exact Scheme.IdealSheafData.comap_support_iff.mpr
        (Scheme.IdealSheafData.comap_support_iff.mpr hy)
    rw [← comap_agree_on_complement_support π Z D] at h1
    exact Scheme.IdealSheafData.comap_support_iff.mp h1

theorem support_of_list_prod_equals_union {X : Scheme.{0}} (L : List X.IdealSheafData) :
    (L.prod.support : Set X) = ⋃ D ∈ L, (D.support : Set X) := by
  induction L with
  | nil =>
      simp [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, ih]
      simp

theorem radical_property_iso_invariant {W Y : Scheme.{0}} (φ : Y ⟶ W) [IsIso φ] (D : W.IdealSheafData)
    (h : is_regular_embedding (D.comap φ).radical) : is_regular_embedding D.radical := by
  have e : D.radical.comap φ = (D.comap φ).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := D),
      vanishing_ideal_comap_open_immersion_smooth_locus_cover_resolution,
      ← Scheme.IdealSheafData.vanishingIdeal_support (I := D.comap φ)]
    congr 1
    apply SetLike.ext'
    ext z
    rw [comap_closed_subset_coe]
    exact Scheme.IdealSheafData.comap_support_iff.symm
  refine is_regular_embedding.local_property_local_check_open_cover _ (fun _ : PUnit.{1} => Y) (fun _ => φ)
    (fun _ => inferInstance) ?_ (fun _ => by rw [e]; exact h)
  intro x
  refine ⟨PUnit.unit, (inv φ) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

theorem smooth_implies_radical_product_property {k : Type} [Field k] {W : Scheme.{0}} (p : W ⟶ Spec (CommRingCat.of k))
    [Smooth p] (E : List W.IdealSheafData) (hE : tale_covering_condition p E) : is_regular_embedding E.prod.radical := by
  have morphism_evaluation_at_points : locally_generated_by_chart p (⊥ : W.IdealSheafData) E := by
    intro x _
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    refine ⟨U, hxU, m, c, a, ∅, h1, h2, h3, ?_⟩
    rw [ideal_sheaf_data_restrict_eq_comap, tale_chart_data.pullback_ideal_eq, affine_patch_empty_is_bot]
    simp
  haveI : IsIso (⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  have hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents
      ↥(⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).toScheme,
      ¬ (((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι).base '' C ⊆ (D.support : Set W)) := by
    intro D hD C hC h_zero_locus_prop
    have hc : locally_principal_ideal (D.comap (asIso ((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι)).hom) :=
      (hE.1 D hD).1.preserved_under_iso_comap _
    apply hc.irreducible_component_not_in_support hC
    intro c h_witness_99
    exact Scheme.IdealSheafData.comap_support_iff.mpr (h_zero_locus_prop ⟨c, h_witness_99, rfl⟩)
  have h := smooth_inductive_condition_holds k W p E ⊥ hE morphism_evaluation_at_points ⊤
    (by rw [TopologicalSpace.Opens.coe_top]; exact isClosed_univ) hcomp
  exact radical_property_iso_invariant _ _ h

end invertible_ideal_sheaf

open invertible_ideal_sheaf in
theorem local_smooth_cover_for_ideal_cone_bound_implication_chain_3 : local_smooth_cover_for_ideal_cone_bound_implication_chain_2 := by
  intro k _ _ X f _ _ _ J left_kernel_of_one_minus_eps
  haveI : IsNoetherian X := noetherian_of_locally_finite_type f
  have h_support_ne_univ : (J.support : Set X) ≠ Set.univ := by
    intro h
    apply left_kernel_of_one_minus_eps
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    exact SetLike.ext' (by rw [h, TopologicalSpace.Closeds.coe_top])
  have hnz : gen_generic_preservation J := ideal_sheaf_support_proper J h_support_ne_univ
  have hE : tale_covering_condition f ([] : List X.IdealSheafData) := smooth_global_condition f
  let s := canonical_field_extension.{0} k X f J hnz [] hE
  have htop : s.ideal s.length = ⊤ :=
    canonical_ext_has_ideal_sheaf_smooth_resolution_5.ideal_sheaf_axiom k X f J hnz [] hE
  let U₀ : X.Opens := J.support.compl
  have inv : ∀ i, i ≤ s.length → ∃ Q : (s.blowup_sequence_term i).IdealSheafData,
      J.comap (s.stratum_inclusion i) = Q * s.ideal i ∧ invertible_ideal_sheaf_locally_principal Q ∧
      gen_generic_preservation (J.comap (s.stratum_inclusion i)) ∧
      (Q.support : Set (s.blowup_sequence_term i)) ⊆ ⋃ D ∈ s.boundary i, (D.support : Set (s.blowup_sequence_term i)) ∧
      (⋃ D ∈ s.boundary i, (D.support : Set (s.blowup_sequence_term i))) ⊆
        (s.stratum_inclusion i) ⁻¹' (J.support : Set X) ∧
      ∃ g : U₀.toScheme ⟶ s.blowup_sequence_term i, g ≫ s.stratum_inclusion i = U₀.ι := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨⊤, ?_, top_ideal_sheaf_data_is_invertible _, ?_, ?_, ?_, ?_⟩
        · rw [s.derivation_closed_ideal_is_zero, Scheme.IdealSheafData.top_mul]
        · rw [blowup_sequence.tower_iso_zero_at_zero]
          exact ideal_sheaf_property_preserved_under_iso s.isoZero J hnz
        · simp [Scheme.IdealSheafData.support_top]
        · rw [s.boundary_zero]
          simp
        · refine ⟨U₀.ι ≫ s.isoZero.inv, ?_⟩
          rw [blowup_sequence.tower_iso_zero_at_zero, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | succ i ih =>
        intro hi
        have hlt : i < s.length := hi
        obtain ⟨Q, hQ, h_bound_38, h_inductive_bound_4, q_diagonal_mul_b, h_bound_cj, g, hg⟩ := ih hlt.le
        haveI : IsNoetherian (s.blowup_sequence_term (i + 1)) := s.tower_object_noetherian (i + 1) hi
        have hb : normalized_blowup (s.blowup_sequence_step i) (s.center i) := s.toblowup_sequence.cosimplicial_object_succ_center_commutative i hlt
        have hcomp : J.comap (s.stratum_inclusion (i + 1)) =
            (J.comap (s.stratum_inclusion i)).comap (s.blowup_sequence_step i) := by
          rw [blowup_sequence.cosimplicial_object_succ_zeroth_map, Scheme.IdealSheafData.comap_comp]
        have divisibility_prop : ((s.center i).support : Set (s.blowup_sequence_term i)) ⊆
            (s.stratum_inclusion i) ⁻¹' (J.support : Set X) := by
          intro y hy
          have h1 : y ∈ (s.ideal i).support :=
            Scheme.IdealSheafData.support_antitone (s.ideal_sheaf_le_2 i hlt) hy
          have h2 : y ∈ (J.comap (s.stratum_inclusion i)).support := by
            rw [hQ, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
              TopologicalSpace.Closeds.coe_sup]
            exact Or.inr h1
          exact Scheme.IdealSheafData.comap_support_iff.mp h2
        refine ⟨Q.comap (s.blowup_sequence_step i) * ideal_sheaf_data_comap (s.blowup_sequence_step i) (s.center i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcomp, hQ, Scheme.IdealSheafData.comap_mul, ← s.tower_index_bound i hlt, mul_assoc]
        · exact (h_bound_38.reindex_T _).mul
            (locally_principal_implies_invertible (invertible_pullback hb))
        · rw [hcomp]
          exact ideal_property_under_comap_power generic_freeness_condition_holds
            (s.blowup_sequence_step i) (s.center i) hb 0 _ _ (by rw [pow_zero, one_mul]) h_inductive_bound_4
        · intro y hy
          rw [SetLike.mem_coe, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
            TopologicalSpace.Closeds.coe_sup, Set.mem_union] at hy
          rw [s.h_tower i hlt]
          have h_extra_49 : ideal_sheaf_data_comap (s.blowup_sequence_step i) (s.center i) ∈
              (s.boundary i).map (ideal_sheaf_data_ker_of_morphism (s.blowup_sequence_step i) (s.center i)) ++
                [ideal_sheaf_data_comap (s.blowup_sequence_step i) (s.center i)] :=
            List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
          rcases hy with hy | hy
          · have hy' : s.blowup_sequence_step i y ∈ ⋃ D ∈ s.boundary i, (D.support : Set (s.blowup_sequence_term i)) :=
              q_diagonal_mul_b (Scheme.IdealSheafData.comap_support_iff.mp hy)
            obtain ⟨D, hD, h_approx_growth⟩ := Set.mem_iUnion₂.mp hy'
            rcases support_of_something_subset_union (s.blowup_sequence_step i) (s.center i) D h_approx_growth with h | h
            · exact Set.mem_iUnion₂.mpr ⟨_, List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨D, hD, rfl⟩)), h⟩
            · exact Set.mem_iUnion₂.mpr ⟨_, h_extra_49, h⟩
          · exact Set.mem_iUnion₂.mpr ⟨_, h_extra_49, hy⟩
        · rw [s.h_tower i hlt]
          intro y hy
          obtain ⟨D', hD', h_witness_57⟩ := Set.mem_iUnion₂.mp hy
          rw [blowup_sequence.cosimplicial_object_succ_zeroth_map, Set.mem_preimage, Scheme.Hom.comp_apply]
          rcases List.mem_append.mp hD' with hD' | hD'
          · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
            have h1 := iterated_comap_ideal_preservation.pullback_support_subset_iterated_comap_ideal_preservation (s.blowup_sequence_step i)
              (s.center i) D h_witness_57
            exact h_bound_cj (Set.mem_iUnion₂.mpr ⟨D, hD, h1⟩)
          · rw [List.mem_singleton] at hD'
            subst hD'
            rw [ideal_sheaf_data_comap_eq] at h_witness_57
            exact divisibility_prop (Scheme.IdealSheafData.comap_support_iff.mp h_witness_57)
        · have h_sigma_9 : (s.center i).comap g = ⊤ := by
            rw [Scheme.IdealSheafData.eq_top_iff_support_empty]
            ext u
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hu
            have h1 := divisibility_prop (Scheme.IdealSheafData.comap_support_iff.mp hu)
            have h2 : s.stratum_inclusion i (g u) = U₀.ι u := by
              rw [← Scheme.Hom.comp_apply, hg]
            rw [Set.mem_preimage, h2] at h1
            exact u.2 h1
          have h_locally_principal_4 : locally_principal_ideal ((s.center i).comap g) := by
            rw [h_sigma_9]
            exact top_ideal_sheaf_satisfies_property _
          obtain ⟨h', hh', -⟩ := hb.2 U₀.toScheme g h_locally_principal_4
          refine ⟨h', ?_⟩
          rw [blowup_sequence.cosimplicial_object_succ_zeroth_map, ← Category.assoc, hh', hg]
  obtain ⟨Q, hQ, h_bound_38, h_inv, q_diagonal_mul_b, h_bound_cj, g, -⟩ := inv s.length le_rfl
  rw [htop, Scheme.IdealSheafData.mul_top] at hQ
  have eval_homogeneous_scaling_integral_nullstellensatz : Smooth (s.toblowup_sequence.top_stratum_inclusion ≫ f) := by
    have := s.tower_morphism_smooth s.length le_rfl
    rwa [tower_resolution_data.tower_map_eq_composition, ← blowup_sequence.cosimplicial_object_last_map_eq_top] at this
  haveI : IsReduced s.toblowup_sequence.top := smooth_over_field_implies_reduced_ideal_sheaf_smooth_resolution _ eval_homogeneous_scaling_integral_nullstellensatz
  have hB : tale_covering_condition (s.toblowup_sequence.top_stratum_inclusion ≫ f) (s.boundary s.length) := by
    have := s.tower_boundary_property_noetherian hE s.length le_rfl
    rwa [tower_resolution_data.tower_map_eq_composition, ← blowup_sequence.cosimplicial_object_last_map_eq_top] at this
  refine ⟨s.toblowup_sequence, ?_, eval_homogeneous_scaling_integral_nullstellensatz, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : X, x ∉ (J.support : Set X) := by
      by_contra hc
      push_neg at hc
      exact h_support_ne_univ (Set.eq_univ_of_forall hc)
    exact ⟨g ⟨x, hx⟩⟩
  · rw [blowup_sequence.cosimplicial_object_last_map_eq_top, hQ]
    refine invertible_nonzero_implies_locally_principal h_bound_38 ?_
    rw [← hQ]
    exact h_inv
  · have hsupp : (((s.boundary s.length).prod).support : Set s.toblowup_sequence.top) =
        s.toblowup_sequence.top_stratum_inclusion ⁻¹' (J.support : Set X) := by
      rw [support_of_list_prod_equals_union, blowup_sequence.cosimplicial_object_last_map_eq_top]
      refine Set.Subset.antisymm h_bound_cj ?_
      intro y hy
      apply q_diagonal_mul_b
      have h1 : y ∈ (J.comap (s.stratum_inclusion s.length)).support :=
        Scheme.IdealSheafData.comap_support_iff.mpr hy
      rwa [hQ] at h1
    rw [vanishing_ideal_radical_characterization _ _ _ hsupp]
    exact smooth_implies_radical_product_property _ _ hB

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
