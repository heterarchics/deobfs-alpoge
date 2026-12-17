import Mathlib
import Background.noetherian_preservation
import Background.flat_ideal_sheaf_pullback
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.closed_immersion_pullback
import Background.scheme_cech_nerve_base
import Background.diagram_morphism_tower
import Background.blowup_ideal_cochain
import Background.ideal_sheaf_cover_invariants
import Background.pullback_torsion_data
import Background.boundary_ideal_tower_data
import Background.ideal_sheaf_local_span
import Background.shift_tower_structure
import Background.toric_chart_extension
import Background.ideal_sheaf_boundary
import Background.ideal_sheaf_list_equiv
import Background.boundary_index_pullback
import Background.smooth_pullback_compatibility
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def covering_data_ideal_sheaf_smooth_resolution.flat_morphism_eq_subst {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} (g : Y ⟶ X)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    {s₁ s₂ : deformation_data_ideal_sheaf_smooth_resolution q I' m' E'} {t₁ t₂ : deformation_data_ideal_sheaf_smooth_resolution p I m E}
    (hs : s₁ = s₂) (ht : t₁ = t₂)
    (c : covering_data_ideal_sheaf_smooth_resolution g s₁.to_ideal_sheaf_data.toblowup_sequence t₁.to_ideal_sheaf_data.toblowup_sequence) :
    covering_data_ideal_sheaf_smooth_resolution g s₂.to_ideal_sheaf_data.toblowup_sequence t₂.to_ideal_sheaf_data.toblowup_sequence := by
  subst hs
  subst ht
  exact c

noncomputable abbrev torsion_data.pullback_tower (T : torsion_data.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (E' : List Y.IdealSheafData) : torsion_data.{u} :=
  (T.pullback_of_structure Y k' q g).set_boundary E'

private theorem top_ideal_support_empty {X : Scheme.{u}} (y : ↥X)
    (h : y ∈ (⊤ : X.IdealSheafData).support) : False := by
  have hb : (⊤ : X.IdealSheafData).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr rfl
  rw [hb] at h
  have h' : y ∈ ((⊥ : TopologicalSpace.Closeds ↥X) : Set ↥X) := h
  rw [TopologicalSpace.Closeds.coe_bot] at h'
  simp at h'

private theorem comap_top_support_empty {A B : Scheme.{u}} (u : B ⟶ A)
    (I : A.IdealSheafData) (htop : I.comap u = ⊤) (y : ↥B) (hz : u.base y ∈ I.support) : False := by
  have hmem : y ∈ (I.comap u).support := Scheme.IdealSheafData.comap_support_iff.mpr hz
  rw [htop] at hmem
  exact top_ideal_support_empty y hmem

private theorem flat_morphism_implies_flat_underlying {X X' : Scheme.{u}} {φ : X' ⟶ X}
    [AlgebraicGeometry.Flat φ] {s' : blowup_sequence X'} {s : blowup_sequence X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) : AlgebraicGeometry.Flat c.top_stratum_inclusion :=
  MorphismProperty.of_isPullback c.covering_data_terminal_pullback.flip inferInstance

private theorem noetherian_tower_objects {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hX : AlgebraicGeometry.IsNoetherian X) (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    ∀ i ≤ d.length, AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have : AlgebraicGeometry.IsNoetherian X := hX
  intro i
  induction i with
  | zero =>
      intro _
      exact noetherian_iso_invariant d.toscheme_tower.isoZero.symm
  | succ n ih =>
      intro hn
      have : AlgebraicGeometry.IsNoetherian (d.obj n) := ih (le_of_lt hn)
      exact noetherian_of_ideal_condition (d.toscheme_tower.blowup_map n hn)

private theorem nondegenerate_ideal_not_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition s) : s.diagram_step_ideal_sheaf ≠ ⊤ := h.1

private theorem tower_zero_length (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u}) :
    (truncation_tower hinv T 0).length = 0 := trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2 _ _ _ _

private theorem single_step_flat_lift {A B : Scheme.{u}} (φ : B ⟶ A)
    (t : scheme_tower A) (t' : scheme_tower B) (ht : t.length = 1) (ht' : t'.length = 1)
    (ψ : t'.obj 0 ⟶ t.obj 0)
    (hψ : t'.isoZero.hom ≫ φ ≫ t.isoZero.inv = ψ) (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat ψ)
    (center_eq_comap_3 : t'.center 0 = (t.center 0).comap ψ) (kernel_nonzero : t'.center 0 ≠ ⊤) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution φ t'.to_sphereLike t.to_sphereLike) := by
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  have hlt : (0 : ℕ) < t.length := by rw [ht]; omega
  have hlt' : (0 : ℕ) < t'.length := by rw [ht']; omega
  have hB : normalized_blowup (t.map 0) (t.center 0) := t.blowup_map 0 hlt
  have hB' : normalized_blowup (t'.map 0) ((t.center 0).comap ψ) := by
    have h := t'.blowup_map 0 hlt'
    rwa [center_eq_comap_3] at h
  obtain ⟨qq, -, h_eq_q⟩ := hB.flat_pullback_factorization ψ hB'
  refine ⟨covering_data_ideal_sheaf_smooth_resolution.length_one_lift_data φ t t' ht ht' qq ?_ ?_ kernel_nonzero⟩
  · rw [hψ]
    exact h_eq_q
  · rw [hψ]
    exact center_eq_comap_3

private theorem flat_lift_with_trivial_comap {k₁ k₂ : Type u}
    [Field k₁] [Field k₂] {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : ideal_sheaf_data_compat_class.{u}) (S : deformation_data_ideal_sheaf_smooth_resolution p₁ I₁ m₁ E₁)
    (S' : deformation_data_ideal_sheaf_smooth_resolution p₂ I₂ m₂ E₂) (hS : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition S)
    (c : covering_data_ideal_sheaf_smooth_resolution g S'.to_sphereLike S.to_sphereLike)
    (htop : (S.diagram_step_ideal_sheaf).comap c.top_stratum_inclusion = ⊤) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution g S'.to_sphereLike (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv S).to_sphereLike) := by
  have := hg
  have : AlgebraicGeometry.Flat c.top_stratum_inclusion := flat_morphism_implies_flat_underlying c
  have h_forall_lt_length : ∀ i : ℕ, i < (S.toric_chart_step hS).toscheme_tower.length →
      ∀ z : ↥((S.toric_chart_step hS).toscheme_tower.obj i),
        z ∈ ((S.toric_chart_step hS).toscheme_tower.center i).support →
        ∀ y : ↥(S'.obj S'.length),
          c.top_stratum_inclusion.base y ≠ ((S.toric_chart_step hS).toscheme_tower.proj i).base z := by
    intro i hi z hz y heq
    have hlen : (S.toric_chart_step hS).toscheme_tower.length = 1 :=
      deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step_length_one ..
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i = 0 := by omega
    subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have z_decomposition : ((S.toric_chart_step hS).toscheme_tower.proj 0).base z ∈ S.diagram_step_ideal_sheaf.support := hz
    have hz2 : c.top_stratum_inclusion.base y ∈ S.diagram_step_ideal_sheaf.support := by
      rw [heq]
      exact z_decomposition
    exact comap_top_support_empty c.top_stratum_inclusion S.diagram_step_ideal_sheaf htop y hz2
  have h_e_eq_zero : (trivial_tower_data (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toscheme_tower.length = 0 := trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2 _ _ _ _
  have e := covering_data_ideal_sheaf_smooth_resolution.flat_lift_chain_map_construction c.top_stratum_inclusion (S.toric_chart_step hS).toscheme_tower h_forall_lt_length
    (trivial_tower_data (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toscheme_tower h_e_eq_zero
  have c2 := covering_data_ideal_sheaf_smooth_resolution.build_combined_tower S.toscheme_tower (S.toric_chart_step hS).toscheme_tower
    S'.toscheme_tower
    (trivial_tower_data (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toscheme_tower c e
  refine ⟨?_⟩
  rw [deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_eq hinv S hS, deformation_data_ideal_sheaf_smooth_resolution.combined_tower_tower_list_eq]
  exact covering_data_ideal_sheaf_smooth_resolution.chain_map_from_covering_data g S'.toscheme_tower
    (S.tow_closure_append_def (S.toric_chart_step hS)).to_sphereLike
    (trivial_tower_data (S'.proj S'.length ≫ p₂) (S'.ideal S'.length) m₂
      (S'.boundary S'.length)).toscheme_tower h_e_eq_zero c2

private theorem flat_lift_center_compatibility {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X₁ X₂ : Scheme.{u}}
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {I₁ : X₁.IdealSheafData} {m₁ : ℕ}
    {E₁ : List X₁.IdealSheafData} {p₂ : X₂ ⟶ Spec (CommRingCat.of k₂)} {I₂ : X₂.IdealSheafData}
    {m₂ : ℕ} {E₂ : List X₂.IdealSheafData} (g : X₂ ⟶ X₁) (hg : AlgebraicGeometry.Flat g)
    (hinv : ideal_sheaf_data_compat_class.{u}) (S : deformation_data_ideal_sheaf_smooth_resolution p₁ I₁ m₁ E₁)
    (S' : deformation_data_ideal_sheaf_smooth_resolution p₂ I₂ m₂ E₂) (hS : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition S)
    (hS' : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition S') (c : covering_data_ideal_sheaf_smooth_resolution g S'.to_sphereLike S.to_sphereLike)
    (center_eq_comap_3 : S'.diagram_step_ideal_sheaf = (S.diagram_step_ideal_sheaf).comap c.top_stratum_inclusion) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution g (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv S').to_sphereLike
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv S).to_sphereLike) := by
  have := hg
  have : AlgebraicGeometry.Flat c.top_stratum_inclusion := flat_morphism_implies_flat_underlying c
  have h1 : (S'.toric_chart_step hS').toscheme_tower.isoZero.hom ≫ c.top_stratum_inclusion ≫
      (S.toric_chart_step hS).toscheme_tower.isoZero.inv
      = c.top_stratum_inclusion ≫ (S.toric_chart_step hS).toscheme_tower.isoZero.inv :=
    Category.id_comp _
  have h2 : c.top_stratum_inclusion ≫ (S.toric_chart_step hS).toscheme_tower.isoZero.inv = c.top_stratum_inclusion :=
    Category.comp_id _
  have hconj : (S'.toric_chart_step hS').toscheme_tower.isoZero.hom ≫ c.top_stratum_inclusion ≫
      (S.toric_chart_step hS).toscheme_tower.isoZero.inv = c.top_stratum_inclusion := h1.trans h2
  obtain ⟨e⟩ := single_step_flat_lift c.top_stratum_inclusion
    (S.toric_chart_step hS).toscheme_tower
    (S'.toric_chart_step hS').toscheme_tower (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step_length_one ..)
    (deformation_data_ideal_sheaf_smooth_resolution.toric_chart_step_length_one ..) c.top_stratum_inclusion hconj
    (flat_morphism_implies_flat_underlying c) center_eq_comap_3 (nondegenerate_ideal_not_top S' hS')
  refine ⟨?_⟩
  rw [deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_eq hinv S hS,
    deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_eq hinv S' hS',
    deformation_data_ideal_sheaf_smooth_resolution.combined_tower_tower_list_eq, deformation_data_ideal_sheaf_smooth_resolution.combined_tower_tower_list_eq]
  exact covering_data_ideal_sheaf_smooth_resolution.build_combined_tower S.toscheme_tower (S.toric_chart_step hS).toscheme_tower
    S'.toscheme_tower (S'.toric_chart_step hS').toscheme_tower c e

private theorem ideal_nonvanishing_pullback (h_boundary_class : boundary_theory_class.{u})
    (topologically_nilpotent_approx : torsion_data.{u})
    (scheme_var : Scheme.{u}) (k' : Type u) [h_field : Field k'] (q_form_on_scaled_imaginary_element : scheme_var ⟶ Spec (CommRingCat.of k'))
    (φ : scheme_var ⟶ topologically_nilpotent_approx.scheme) (hφ : AlgebraicGeometry.Flat φ)
    (I' : scheme_var.IdealSheafData) (E2 : List scheme_var.IdealSheafData)
    (nilpotent_approx_bound : ideal_sheaf_list_equivalence.valid_triple topologically_nilpotent_approx)
    (hsn_consequence : ideal_sheaf_list_equivalence.valid_triple (@torsion_data.mk k' h_field scheme_var q_form_on_scaled_imaginary_element I' topologically_nilpotent_approx.mult E2))
    (hI' : I' = topologically_nilpotent_approx.ideal.comap φ)
    (implies_euclidean_plane : torsion_data.equivalent_non_top E2 (topologically_nilpotent_approx.boundary.map fun D => D.comap φ))
    (h_sheaf_condition : ∀ (A : topologically_nilpotent_approx.scheme.IdealSheafData) (y : ↥scheme_var),
      ideal_sheaf_order (A.comap φ) y = ideal_sheaf_order A (φ y)) :
    (minimal_cover_size I' topologically_nilpotent_approx.mult E2 ≠ 0 → minimal_cover_size topologically_nilpotent_approx.ideal topologically_nilpotent_approx.mult topologically_nilpotent_approx.boundary ≠ 0) ∧
      (minimal_cover_size topologically_nilpotent_approx.ideal topologically_nilpotent_approx.mult topologically_nilpotent_approx.boundary ≠ 0 →
        ((refined_ideal_sheaf topologically_nilpotent_approx.ideal topologically_nilpotent_approx.mult topologically_nilpotent_approx.boundary).comap φ = ⊤ ∨
          (minimal_cover_size I' topologically_nilpotent_approx.mult E2 ≠ 0 ∧
            refined_ideal_sheaf I' topologically_nilpotent_approx.mult E2 = (refined_ideal_sheaf topologically_nilpotent_approx.ideal topologically_nilpotent_approx.mult topologically_nilpotent_approx.boundary).comap φ))) := by
  classical
  have := hφ
  subst hI'
  have torsion_set_boundary : (@torsion_data.mk k' h_field scheme_var q_form_on_scaled_imaginary_element (topologically_nilpotent_approx.ideal.comap φ) topologically_nilpotent_approx.mult E2).set_boundary
      (topologically_nilpotent_approx.boundary.map fun D => D.comap φ) = topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ :=
    torsion_data.eq_iff_tendsto_zero scheme_var topologically_nilpotent_approx.mult rfl rfl rfl
  have h_valid_triple_3 : ideal_sheaf_list_equivalence.valid_triple (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ) := by
    rw [← torsion_set_boundary]
    exact ideal_sheaf_list_equivalence.boundary_extension_preserves_property h_boundary_class _ hsn_consequence _ implies_euclidean_plane
  have hP : ideal_sheaf_list_equivalence.boundary_morphism_structure topologically_nilpotent_approx scheme_var k' q_form_on_scaled_imaginary_element φ :=
    ideal_sheaf_list_equivalence.boundary_morphism_structure.flat_pullback_compatibility h_boundary_class topologically_nilpotent_approx nilpotent_approx_bound.valid scheme_var k' q_form_on_scaled_imaginary_element φ h_valid_triple_3.valid h_sheaf_condition
  have exists_orthogonal_nilpotent_element : minimal_cover_size (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).ideal (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).mult
      (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).boundary = minimal_cover_size (topologically_nilpotent_approx.ideal.comap φ) topologically_nilpotent_approx.mult E2 :=
    (ideal_sheaf_list_equivalence.ideal_sheaf_list_fn_invariant_under_perm (topologically_nilpotent_approx.ideal.comap φ) topologically_nilpotent_approx.mult implies_euclidean_plane).symm
  have h_refined_sheaf : refined_ideal_sheaf (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).ideal (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).mult
      (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).boundary = refined_ideal_sheaf (topologically_nilpotent_approx.ideal.comap φ) topologically_nilpotent_approx.mult E2 :=
    (ideal_sheaf_list_equivalence.ideal_sheaf_list_fn_invariant_under_perm2 (topologically_nilpotent_approx.ideal.comap φ) topologically_nilpotent_approx.mult implies_euclidean_plane).symm
  refine ⟨?_, ?_⟩
  · intro kernel_nonzero
    have hne' : minimal_cover_size (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).ideal (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).mult
        (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).boundary ≠ 0 := by
      rw [exists_orthogonal_nilpotent_element]
      exact kernel_nonzero
    exact (ideal_sheaf_list_equivalence.pullback_invariant_nonzero_and_le h_boundary_class topologically_nilpotent_approx scheme_var k' q_form_on_scaled_imaginary_element φ nilpotent_approx_bound h_valid_triple_3 hP hne').1
  · intro h0
    by_cases hz : minimal_cover_size (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).ideal (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).mult
        (topologically_nilpotent_approx.pullback_of_structure scheme_var k' q_form_on_scaled_imaginary_element φ).boundary = 0
    · exact Or.inl (ideal_sheaf_list_equivalence.trivial_comap_implies_top h_boundary_class topologically_nilpotent_approx scheme_var k' q_form_on_scaled_imaginary_element φ nilpotent_approx_bound h_valid_triple_3 hP h0
        (Or.inl hz))
    · have hle := (ideal_sheaf_list_equivalence.pullback_le_or_zero_invariant h_boundary_class topologically_nilpotent_approx scheme_var k' q_form_on_scaled_imaginary_element φ nilpotent_approx_bound h_valid_triple_3
        hP).resolve_left hz
      rw [ideal_sheaf_list_equivalence.le_iff_lt_or_eq_chain] at hle
      rcases hle with hlt | ⟨hm, hx, hs⟩
      · exact Or.inl (ideal_sheaf_list_equivalence.trivial_comap_implies_top h_boundary_class topologically_nilpotent_approx scheme_var k' q_form_on_scaled_imaginary_element φ nilpotent_approx_bound h_valid_triple_3 hP h0
          (Or.inr hlt))
      · refine Or.inr ⟨?_, ?_⟩
        · rw [← exists_orthogonal_nilpotent_element]
          exact hz
        · rw [← h_refined_sheaf]
          exact ideal_sheaf_list_equivalence.pullback_characteristic_subvariety_eq_comap h_boundary_class topologically_nilpotent_approx scheme_var k' q_form_on_scaled_imaginary_element φ nilpotent_approx_bound h_valid_triple_3 hP
            hm.symm hx.symm
            (ideal_sheaf_list_equivalence.characteristic_subvariety_image_under_pullback topologically_nilpotent_approx scheme_var k' q_form_on_scaled_imaginary_element φ hs)

private theorem tower_flat_lift_dichotomy
    (h_boundary_class : boundary_theory_class.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (hE : torsion_data.equivalent_non_top E' (T.boundary.map fun D => D.comap g))
    (hT' : ideal_sheaf_list_equivalence.valid_triple (T.pullback_tower Y k' q g E'))
    (add_order_eq_n : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.stratum_inclusion = pB →
      ∀ (bounded_rational_matrix_lie_algebra_height_and_submodule : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@torsion_data.mk T.base T.instField B pB bounded_rational_matrix_lie_algebra_height_and_submodule T.mult EB).good_hypotheses →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), ideal_sheaf_order (A.comap a) z = ideal_sheaf_order A (a z))
    (S : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (S' : deformation_data_ideal_sheaf_smooth_resolution (T.pullback_tower Y k' q g E').stratum_inclusion
      (T.pullback_tower Y k' q g E').ideal (T.pullback_tower Y k' q g E').mult
      (T.pullback_tower Y k' q g E').boundary)
    (nilpotent_approx_bound : ideal_sheaf_list_equivalence.valid_triple (shift_tower_structure T S))
    (hsn_consequence : ideal_sheaf_list_equivalence.valid_triple
      (shift_tower_structure (T.pullback_tower Y k' q g E') S'))
    (c : covering_data_ideal_sheaf_smooth_resolution g S'.to_sphereLike S.to_sphereLike) :
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition S' →
        minimal_cover_size (shift_tower_structure T S).ideal (shift_tower_structure T S).mult
          (shift_tower_structure T S).boundary ≠ 0) ∧
      (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition S →
        Nonempty (covering_data_ideal_sheaf_smooth_resolution g S'.to_sphereLike
            (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv S).to_sphereLike) ∨
          (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition S' ∧
            Nonempty (covering_data_ideal_sheaf_smooth_resolution g
              (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv S').to_sphereLike
              (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv S).to_sphereLike))) := by
  classical
  have flat_instance_3 : AlgebraicGeometry.Flat g := hg
  have h_flat_4 : @AlgebraicGeometry.Flat (T.pullback_tower Y k' q g E').scheme T.scheme g := hg
  have hflt : AlgebraicGeometry.Flat c.top_stratum_inclusion := flat_morphism_implies_flat_underlying c
  have hN : ∀ i : ℕ, i ≤ S.length → AlgebraicGeometry.IsNoetherian (S.obj i) :=
    noetherian_tower_objects hT.valid.noetherian_scheme_from_condition S
  have hN' : ∀ i : ℕ, i ≤ S'.length → AlgebraicGeometry.IsNoetherian (S'.obj i) :=
    noetherian_tower_objects hT'.valid.noetherian_scheme_from_condition S'
  obtain ⟨h_intro_var_4, boundary_transfer⟩ := covering_data_ideal_sheaf_smooth_resolution.flat_stratification_ideal_boundary_transfer S S' c rfl hE hN hN'
  have hsq : IsPullback c.top_stratum_inclusion (S'.proj S'.length) (S.proj S.length) g := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.deformation_data_proj_eq_underlying_proj S S.length,
      deformation_data_ideal_sheaf_smooth_resolution.deformation_data_proj_eq_underlying_proj S' S'.length]
    exact c.covering_data_terminal_pullback
  have h_sheaf_condition : ∀ (A : (S.obj S.length).IdealSheafData) (y : ↥(S'.obj S'.length)),
      ideal_sheaf_order (A.comap c.top_stratum_inclusion) y = ideal_sheaf_order A (c.top_stratum_inclusion y) :=
    fun A y => add_order_eq_n (S.obj S.length) (S.proj S.length) (S.proj S.length ≫ T.stratum_inclusion) rfl
      (S.ideal S.length) (S.boundary S.length) nilpotent_approx_bound.valid (S'.obj S'.length) c.top_stratum_inclusion
      (S'.proj S'.length) hsq A y
  have construction_bound := ideal_nonvanishing_pullback h_boundary_class (shift_tower_structure T S)
    (S'.obj S'.length) k' (S'.proj S'.length ≫ q) c.top_stratum_inclusion
    (flat_morphism_implies_flat_underlying c) (S'.ideal S'.length) (S'.boundary S'.length)
    nilpotent_approx_bound hsn_consequence h_intro_var_4 boundary_transfer h_sheaf_condition
  refine ⟨fun h_theta_bounds => construction_bound.1
    (shift_ideal_nonzero (T.pullback_tower Y k' q g E') S' h_theta_bounds), ?_⟩
  intro h_theta_param
  have h0 := shift_ideal_nonzero T S h_theta_param
  rcases construction_bound.2 h0 with h_forall_lt_length | ⟨hne', h_neq_or⟩
  · exact Or.inl
      (flat_lift_with_trivial_comap g hg hinv S S' h_theta_param c h_forall_lt_length)
  · have h_theta_bounds : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition S' :=
      nonzero_ideal_mult_boundary_implies_valid h_boundary_class (T.pullback_tower Y k' q g E') S'
        hsn_consequence hne'
    exact Or.inr ⟨h_theta_bounds, flat_lift_center_compatibility g hg hinv S S' h_theta_param h_theta_bounds c h_neq_or⟩

private theorem tower_stepwise_flat_lift_existence
    (h_boundary_class : boundary_theory_class.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hg : AlgebraicGeometry.Flat g) (E' : List Y.IdealSheafData)
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (hE : torsion_data.equivalent_non_top E' (T.boundary.map fun D => D.comap g))
    (hT' : ideal_sheaf_list_equivalence.valid_triple (T.pullback_tower Y k' q g E'))
    (add_order_eq_n : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.stratum_inclusion = pB →
      ∀ (bounded_rational_matrix_lie_algebra_height_and_submodule : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@torsion_data.mk T.base T.instField B pB bounded_rational_matrix_lie_algebra_height_and_submodule T.mult EB).good_hypotheses →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), ideal_sheaf_order (A.comap a) z = ideal_sheaf_order A (a z))
    (n : ℕ) :
    n ≤ tower_length_ideal_sheaf_smooth_resolution hinv T →
    ∃ j : ℕ,
      (∀ j' : ℕ, j' < j →
        deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (truncation_tower hinv (T.pullback_tower Y k' q g E') j')) ∧
      Nonempty (covering_data_ideal_sheaf_smooth_resolution g
        (truncation_tower hinv (T.pullback_tower Y k' q g E') j).to_sphereLike
        (truncation_tower hinv T n).to_sphereLike) := by
  have := hg
  induction n with
  | zero =>
    intro _
    refine ⟨0, fun j' hj' => absurd hj' (Nat.not_lt_zero j'), ⟨?_⟩⟩
    refine covering_data_ideal_sheaf_smooth_resolution.flat_lift_chain_map_construction g (truncation_tower hinv T 0).toscheme_tower ?_
      (truncation_tower hinv (T.pullback_tower Y k' q g E') 0).toscheme_tower
      (tower_zero_length hinv (T.pullback_tower Y k' q g E'))
    intro i hi
    exact absurd hi (by rw [tower_zero_length hinv T]; exact Nat.not_lt_zero i)
  | succ n ih =>
    intro hn
    have hn' : n < tower_length_ideal_sheaf_smooth_resolution hinv T := lt_of_lt_of_le (Nat.lt_succ_self n) hn
    obtain ⟨j, h_index_exists_2, hc⟩ := ih (le_of_lt hn')
    obtain ⟨c⟩ := hc
    have h_theta_param : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (truncation_tower hinv T n) :=
      below_minimal_no_termination hinv T.stratum_inclusion T.ideal T.mult T.boundary n hn'
    rcases (tower_flat_lift_dichotomy h_boundary_class hinv T Y k' q g hg E' hT hE hT' add_order_eq_n
      (truncation_tower hinv T n)
      (truncation_tower hinv (T.pullback_tower Y k' q g E') j)
      (step_preserves_validity h_boundary_class hinv T hT n)
      (step_preserves_validity h_boundary_class hinv
        (T.pullback_tower Y k' q g E') hT' j) c).2 h_theta_param with h | ⟨h_theta_bounds, h⟩
    · exact ⟨j, h_index_exists_2, h⟩
    · refine ⟨j + 1, ?_, h⟩
      intro j' hj'
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj') with h1 | h1
      · exact h_index_exists_2 j' h1
      · rw [h1]
        exact h_theta_bounds

theorem tower_flat_morphism_pullback
    (h_boundary_class : boundary_theory_class.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (E' : List Y.IdealSheafData)
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (hE : torsion_data.equivalent_non_top E' (T.boundary.map fun D => D.comap g))
    (hT' : ideal_sheaf_list_equivalence.valid_triple (T.pullback_tower Y k' q g E'))
    (add_order_eq_n : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.stratum_inclusion = pB →
      ∀ (bounded_rational_matrix_lie_algebra_height_and_submodule : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@torsion_data.mk T.base T.instField B pB bounded_rational_matrix_lie_algebra_height_and_submodule T.mult EB).good_hypotheses →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b g →
          ∀ (A : B.IdealSheafData) (z : ↥Q), ideal_sheaf_order (A.comap a) z = ideal_sheaf_order A (a z)) :
    stratification_lift g
      (resolve_structure_from_data hinv (T.pullback_tower Y k' q g E')).toblowup_sequence
      (resolve_structure_from_data hinv T).toblowup_sequence := by
  classical
  have hg : AlgebraicGeometry.Flat g := inferInstance
  obtain ⟨j, h_index_exists_2, hc⟩ := tower_stepwise_flat_lift_existence h_boundary_class hinv T Y k' q g hg E'
    hT hE hT' add_order_eq_n (tower_length_ideal_sheaf_smooth_resolution hinv T) le_rfl
  obtain ⟨c⟩ := hc
  have h_not_good_condition : ¬ deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition
      (truncation_tower hinv (T.pullback_tower Y k' q g E') j) := by
    intro h_theta_bounds
    refine (tower_flat_lift_dichotomy h_boundary_class hinv T Y k' q g hg E' hT hE hT' add_order_eq_n
      (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T))
      (truncation_tower hinv (T.pullback_tower Y k' q g E') j)
      (step_preserves_validity h_boundary_class hinv T hT
        (tower_length_ideal_sheaf_smooth_resolution hinv T))
      (step_preserves_validity h_boundary_class hinv
        (T.pullback_tower Y k' q g E') hT' j) c).1 h_theta_bounds ?_
    exact final_step_boundary_is_zero h_boundary_class hinv T hT
  have h_witt_eval_idiom : minimal_termination_step hinv (T.pullback_tower Y k' q g E').stratum_inclusion
      (T.pullback_tower Y k' q g E').ideal (T.pullback_tower Y k' q g E').mult
      (T.pullback_tower Y k' q g E').boundary = j :=
    minimal_step_unique hinv (T.pullback_tower Y k' q g E').stratum_inclusion
      (T.pullback_tower Y k' q g E').ideal (T.pullback_tower Y k' q g E').mult
      (T.pullback_tower Y k' q g E').boundary j
      ((deformation_data_ideal_sheaf_smooth_resolution.extend_index_condition_iff hinv
        (trivial_tower_data (T.pullback_tower Y k' q g E').stratum_inclusion
          (T.pullback_tower Y k' q g E').ideal (T.pullback_tower Y k' q g E').mult
          (T.pullback_tower Y k' q g E').boundary) j).mpr h_not_good_condition) h_index_exists_2
  rw [resolve_structure_unfold, resolve_structure_unfold, canonical_extension_eq_iterate,
    canonical_extension_eq_iterate, h_witt_eval_idiom]
  exact covering_data_ideal_sheaf_smooth_resolution.covering_data_implies_relation c

private theorem smooth_of_pullback_right {X Y B Q : Scheme.{u}} {hm : Y ⟶ X}
    [AlgebraicGeometry.Smooth hm] {b : B ⟶ X} {a : Q ⟶ B} {b' : Q ⟶ Y}
    (hsq : IsPullback a b' b hm) : AlgebraicGeometry.Smooth a :=
  MorphismProperty.of_isPullback hsq.flip inferInstance

theorem smooth_tangential_constructibility
    (h_boundary_class : boundary_theory_class.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (hT : ideal_sheaf_list_equivalence.valid_triple T)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (_hq : h ≫ T.stratum_inclusion = q) (E' : List Y.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E')
    (hT' : ideal_sheaf_list_equivalence.valid_triple ((T.pullback_structure Y q h).set_boundary E')) :
    stratification_lift h
      (resolve_structure_from_data hinv ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence
      (resolve_structure_from_data hinv T).toblowup_sequence := by
  have : AlgebraicGeometry.Flat h := inferInstance
  have implies_euclidean_plane : torsion_data.equivalent_non_top E' (T.boundary.map fun D => D.comap h) := hE.symm
  have iterated_tower_bounds_2 : ideal_sheaf_list_equivalence.valid_triple (T.pullback_tower Y T.base q h E') := hT'
  have add_order_eq_n : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.stratum_inclusion = pB →
      ∀ (bounded_rational_matrix_lie_algebra_height_and_submodule : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@torsion_data.mk T.base T.instField B pB bounded_rational_matrix_lie_algebra_height_and_submodule T.mult EB).good_hypotheses →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B) (b' : Q ⟶ Y), IsPullback a b' b h →
          ∀ (A : B.IdealSheafData) (z : ↥Q), ideal_sheaf_order (A.comap a) z = ideal_sheaf_order A (a z) := by
    intro B b pB uniform_height_bound_for_large_k bounded_rational_matrix_lie_algebra_height_and_submodule EB hvalid Q a b' hsq A z
    have : CharZero T.base := hvalid.charZero
    have : AlgebraicGeometry.Smooth pB := hvalid.smooth
    have : AlgebraicGeometry.Smooth a := smooth_of_pullback_right hsq
    exact smooth_comap_ideal_sheaf_stalk_eq T.base pB a A z
  exact tower_flat_morphism_pullback h_boundary_class hinv T Y T.base q h E' hT implies_euclidean_plane iterated_tower_bounds_2 add_order_eq_n

end ideal_sheaf_smooth_resolution

end
