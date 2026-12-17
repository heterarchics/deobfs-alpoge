import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_multiplicity
import Background.closed_immersion_pullback
import Background.comap_ideal_sheaf
import Background.ideal_sheaf_conditions
import Background.ideal_sheaf_conditions_2
import Background.isovariant_data_transport
import Background.boundary_support_sets
import Background.ideal_sheaf_pullback_tower
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.thomassen_char_ideal_support
import Background.resolution_singularity_inductive
import Background.boundary_ideal_goodness
import Background.ideal_sheaf_congruence
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem respects_equality_ideal_sheaf_smooth_resolution_7 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N') (morphism_evaluation_at_points : Z = Z')
    (h : ideal_sheaf_relation_aux W p N μ Mem Z) : ideal_sheaf_relation_aux W p' N' μ Mem Z' := by
  subst hp
  subst hN
  subst morphism_evaluation_at_points
  exact h

private theorem relation_respects_eq_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m m' : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : m = m') (h : ideal_sheaf_relation W p I m Mem Z) :
    ideal_sheaf_relation W p I m' Mem Z := by
  subst hm
  exact h

private theorem boundary_support_membership {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) (J : (s.obj i).IdealSheafData)
    (left_kernel_of_one_minus_eps : J ∈ s.boundary i) (x : ↥(s.obj i))
    (hx : x ∈ (J.support : Set ↥(s.obj i))) : x ∈ (s.tower_step_to_data i).boundary_support_set_isovariant_data_transport := by
  refine (isov_data_structure.boundary_support_set_iff (s.tower_step_to_data i) x).2 ⟨J, ?_, hx⟩
  rw [deformation_data_ideal_sheaf_smooth_resolution.tower_step_to_data_boundary]
  exact left_kernel_of_one_minus_eps

private theorem list_get_zero_eq_head {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (h0 : 0 < l.length) : l.get ⟨0, h0⟩ = a := by
  subst hl
  rfl

private theorem list_get_nonzero_mem_tail {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (idx : Fin l.length) (hidx : (idx : ℕ) ≠ 0) : l.get idx ∈ L := by
  subst hl
  obtain ⟨n, hn⟩ := idx
  cases n with
  | zero => exact absurd rfl hidx
  | succ m =>
      have hm : m < L.length := by simpa using hn
      show L.get ⟨m, hm⟩ ∈ L
      simp

private theorem ideal_list_nth_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : tower_with_ideal_data p I m E) (I' : X.IdealSheafData) (m' : ℕ)
    (hI : I' = I) (hm : m' = m) (i : ℕ) (hi : i ≤ s.length) :
    (scheme_tower.to_diagram s.toblowup_sequence).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I' m' i = s.ideal i := by
  subst hI
  subst hm
  exact deformation_data_ideal_sheaf_smooth_resolution.extended_chain_ideal_extraction s i hi

private theorem relation_transport_eq {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    (hfp : LocallyOfFiniteType p) (h_monotone_cond : LocallyOfFiniteType p')
    {A A' H H' : X.IdealSheafData} {μ μ' : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H') (hμ : μ = μ')
    (hyp : @ideal_sheaf_local_covering_condition k _ X p hfp A μ H) :
    @ideal_sheaf_local_covering_condition k _ X p' h_monotone_cond A' μ' H' := by
  subst hp
  subst hA
  subst hH
  subst hμ
  exact hyp

private theorem iterate_one_is_identity {k : Type u} [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (hfp : LocallyOfFiniteType p)
    (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    @ideal_sheaf_smooth_resolution.optimal_ideal_sheaf k _ _ X p hfp I m = I := by
  subst hm
  exact ideal_sheaf_smooth_resolution.multiplicity_one_eq_ideal k p I

private theorem support_subset_smooth_center (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u})
    (boolean_component_weight : S.good_hypotheses) [LocallyOfFiniteType S.stratum_inclusion]
    (add_order_eq_n : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ ((S.mult : ℕ) : ℕ∞)) (hm1 : S.mult = 1)
    (H : S.scheme.IdealSheafData)
    (hH : ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H)
    (u : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) (t : ℕ) (ht : t ≤ u.length)
    (locally_finite_type_6 : LocallyOfFiniteType (u.proj t ≫ S.stratum_inclusion))
    (smooth_proj : Smooth (u.proj t ≫ S.stratum_inclusion))
    (h_char_zero_2 : CharZero S.base) :
    ((u.ideal t).support : Set ↥(u.obj t))
      ⊆ ((u.toscheme_tower.image_indices t H).support : Set ↥(u.obj t)) := by
  have := locally_finite_type_6
  have := smooth_proj
  have := h_char_zero_2
  have hadm := boundary_chain_ideal_sheaf_data_step h_nonzero_points_sum S boolean_component_weight add_order_eq_n H hH u t ht
  have hsub := hadm.support_subset_of_relation (le_of_eq hm1.symm)
  rw [stratification_ideal_multiplicity.eval_eq_tower_map u H t] at hsub
  intro x hx
  apply hsub
  rw [ideal_sheaf_smooth_resolution.ideal_sheaf_vanishing_set_mem]
  have hcoe : ((S.mult : ℕ) : ℕ∞) = 1 := by simp [hm1]
  rw [hcoe]
  exact (ideal_sheaf_smooth_resolution.multiplicity_pos_iff_support (u.ideal t) x).2 hx

private theorem construction_ideal_sheaf_smooth_resolution {k : Type u} [Field k] {W : Scheme.{u}}
    (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (Mem : Set ↥W) (Z : W.IdealSheafData) (derivation_structure_standard_etale_charts : W.IdealSheafData)
    (h_smooth_7 : ideal_sheaf_smooth_over_field p derivation_structure_standard_etale_charts)
    (nat_le_mul_height : (↑N.support : Set ↥W) ⊆ (↑derivation_structure_standard_etale_charts.support : Set ↥W))
    (h_restricted_prod : (↑Z.support : Set ↥W) ⊆ (↑derivation_structure_standard_etale_charts.support : Set ↥W))
    (p_j_eq_two_false : IsOpen (⇑derivation_structure_standard_etale_charts.subschemeι ⁻¹' (↑Z.support : Set ↥W)) ∨
      ∃ J : derivation_structure_standard_etale_charts.subscheme.IdealSheafData, gen_generic_preservation J ∧
        (∀ x : ↥derivation_structure_standard_etale_charts.subscheme, derivation_structure_standard_etale_charts.subschemeι x ∉ Mem →
          ∃ V : derivation_structure_standard_etale_charts.subscheme.Opens, x ∈ V ∧
            J.comap V.ι = (N.comap derivation_structure_standard_etale_charts.subschemeι).comap V.ι) ∧
        ideal_sheaf_relation derivation_structure_standard_etale_charts.subscheme (derivation_structure_standard_etale_charts.subschemeι ≫ p) J 1 (⇑derivation_structure_standard_etale_charts.subschemeι ⁻¹' Mem)
          (Z.comap derivation_structure_standard_etale_charts.subschemeι)) :
    ideal_sheaf_relation_aux W p N 1 Mem Z := by
  have open_immersion_iso : IsOpenImmersion (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) :=
    opaque_X_property_from_group_data.h_open_immersion_2 _ _
  have v_le_bound_expr : ∀ x : ↥(derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι).subscheme,
      (⊤ : W.Opens).ι ((derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι).subschemeι x)
        = derivation_structure_standard_etale_charts.subschemeι ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) x) := by
    intro x
    have hc := comap_subscheme_map_commutes (⊤ : W.Opens).ι derivation_structure_standard_etale_charts
    have h2 := congrArg
      (fun f : (derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι).subscheme ⟶ W => f.base x) hc
    simpa using h2.symm
  have h_support_comap : ∀ y, y ∈ (N.comap (⊤ : W.Opens).ι).support →
      y ∈ (derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [ideal_sheaf_smooth_resolution.comap_ideal_sheaf_support] at hy ⊢
    exact nat_le_mul_height hy
  have h_support_2 : ∀ y, y ∈ (Z.comap (⊤ : W.Opens).ι).support →
      y ∈ (derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [ideal_sheaf_smooth_resolution.comap_ideal_sheaf_support] at hy ⊢
    exact h_restricted_prod hy
  rcases p_j_eq_two_false with base_result_concludes_main_package | ⟨J, case_split, ideal_sheaf_data_3, ideal_sheaf_support⟩
  · refine ideal_sheaf_relation_aux.pair_growth_function (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι)
      (fun _ _ => opaque_X_property_from_group_data.open_immersion _ p derivation_structure_standard_etale_charts h_smooth_7)
      (fun _ _ => h_support_comap) (fun _ _ => h_support_2)
      (fun _ _ => none) ?_ ?_ ?_ ?_
    · intro _ _ _
      have key : IsOpen (⇑(ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹'
          (⇑derivation_structure_standard_etale_charts.subschemeι ⁻¹' (↑Z.support : Set ↥W))) :=
        ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ
          (⟨_, base_result_concludes_main_package⟩ : derivation_structure_standard_etale_charts.subscheme.Opens)).isOpen
      convert key using 1
      ext x
      simp only [Set.mem_preimage]
      rw [← v_le_bound_expr x]
      exact ideal_sheaf_smooth_resolution.comap_ideal_sheaf_support (⊤ : W.Opens).ι Z _
    · intro _ _ _ j_eq_inv_mul; exact absurd j_eq_inv_mul (by simp)
    · intro _ _ _ j_eq_inv_mul; exact absurd j_eq_inv_mul (by simp)
    · intro _ _ _ j_eq_inv_mul; exact absurd j_eq_inv_mul (by simp)
  · refine ideal_sheaf_relation_aux.pair_growth_function (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι)
      (fun _ _ => opaque_X_property_from_group_data.open_immersion _ p derivation_structure_standard_etale_charts h_smooth_7)
      (fun _ _ => h_support_comap) (fun _ _ => h_support_2)
      (fun _ _ => some (J.comap (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts))) ?_ ?_ ?_ ?_
    · intro _ _ hcon; exact absurd hcon (by simp)
    · intro _ _ geometric_sum_divisibility j_eq_inv_mul
      obtain rfl : geometric_sum_divisibility = J.comap (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) := by simpa using j_eq_inv_mul.symm
      exact opaque_X_property_from_group_data.h_prop _ J case_split
    · intro _ _ geometric_sum_divisibility j_eq_inv_mul x hx
      obtain rfl : geometric_sum_divisibility = J.comap (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) := by simpa using j_eq_inv_mul.symm
      have hx' : derivation_structure_standard_etale_charts.subschemeι ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) x) ∉ Mem := by
        intro hc
        apply hx
        have hkx := v_le_bound_expr x
        simpa [hkx] using hc
      obtain ⟨V, hV, prime_spec⟩ := ideal_sheaf_data_3 _ hx'
      refine ⟨(ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V, hV, ?_⟩
      have e1 : ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V).ι
            ≫ ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts
          = Scheme.Hom.resLE (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) V
              ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V) le_rfl ≫ V.ι :=
        (Scheme.Hom.resLE_comp_ι _ _).symm
      calc (J.comap (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts)).comap
              ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V).ι
          = J.comap (((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V).ι
              ≫ ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = J.comap (Scheme.Hom.resLE (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) V
              ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V) le_rfl ≫ V.ι) := by rw [e1]
        _ = (J.comap V.ι).comap (Scheme.Hom.resLE (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) V
              ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V) le_rfl) :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = ((N.comap derivation_structure_standard_etale_charts.subschemeι).comap V.ι).comap
              (Scheme.Hom.resLE (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) V
                ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V) le_rfl) := by rw [prime_spec]
        _ = (N.comap derivation_structure_standard_etale_charts.subschemeι).comap
              (Scheme.Hom.resLE (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) V
                ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V) le_rfl ≫ V.ι) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = (N.comap derivation_structure_standard_etale_charts.subschemeι).comap
              (((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V).ι
                ≫ ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) := by rw [e1]
        _ = ((N.comap derivation_structure_standard_etale_charts.subschemeι).comap (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts)).comap
              ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V).ι :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = (N.comap (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts ≫ derivation_structure_standard_etale_charts.subschemeι)).comap
              ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (N.comap ((derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι)).comap
              ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V).ι := by
              rw [comap_subscheme_map_commutes]
        _ = ((N.comap (⊤ : W.Opens).ι).comap (derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι).subschemeι).comap
              ((ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
    · intro _ _ geometric_sum_divisibility j_eq_inv_mul
      obtain rfl : geometric_sum_divisibility = J.comap (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) := by simpa using j_eq_inv_mul.symm
      have hpc := ideal_sheaf_relation.open_immersion_preserves_gen_generic opaque_X_property_from_group_data ideal_sheaf_support
        (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts)
      have e2 : ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts ≫ (derivation_structure_standard_etale_charts.subschemeι ≫ p)
          = (derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι).subschemeι ≫ ((⊤ : W.Opens).ι ≫ p) :=
        comap_subscheme_map_commutes_with_composition _ _ _
      have eval_rename_sum_inr_eq_aeval_map : (⇑(ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts) ⁻¹' (⇑derivation_structure_standard_etale_charts.subschemeι ⁻¹' Mem))
          = ⇑((derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι) ⁻¹' Mem := by
        ext x
        simp only [Set.mem_preimage]
        rw [← v_le_bound_expr x]
        simp
      have bounded_rational_projection_from_linear_map : (Z.comap derivation_structure_standard_etale_charts.subschemeι).comap (ideal_sheaf_comap_subscheme_map (⊤ : W.Opens).ι derivation_structure_standard_etale_charts)
          = (Z.comap (⊤ : W.Opens).ι).comap (derivation_structure_standard_etale_charts.comap (⊤ : W.Opens).ι).subschemeι := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          comap_subscheme_map_commutes]
      rw [e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map] at hpc
      exact hpc

namespace stratification_ideal_multiplicity

theorem main_resolution_mult_one (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hopen : ∀ (k : Type u) [Field k], ideal_sheaf_open_immersion_class k)
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T) (h_nonzero_conductor : T.mult = 1) :
    resolution_goodness_condition hinv A P T h := by
  intro hft main_conjunction_third_group_holds i hi
  have h_locally_finite_type_7 : LocallyOfFiniteType ((boundary_chain_full_length T h.valid hinv A).proj
      (boundary_chain_full_length T h.valid hinv A).length ≫
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion) := hft
  have h_surj_9 : (atlas_tower_lift_construction.atlas_chart_object T h.valid).good_hypotheses := restricted_stratum_nonempty h_nonzero_points_sum P T h
  have comap_witness : ∀ x : ↥(atlas_tower_lift_construction.atlas_chart_object T h.valid).scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.atlas_chart_object T h.valid).ideal x
        ≤ (((atlas_tower_lift_construction.atlas_chart_object T h.valid).mult : ℕ) : ℕ∞) :=
    ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P T h
  have hS1 : (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult = 1 := by
    simp [atlas_tower_lift_construction.pullback_mult_simp, atlas_tower_lift_construction.multiplicity_index, h_nonzero_conductor, ideal_sheaf_smooth_resolution.factorial_times_lcm_one_eq_one]
  have local_smoothness : 1 ≤ (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult := le_of_eq hS1.symm
  have hcz : CharZero (atlas_tower_lift_construction.atlas_chart_object T h.valid).base := h_surj_9.charZero
  have char_coeff_nonneg : Smooth ((boundary_chain_full_length T h.valid hinv A).proj
      (boundary_chain_full_length T h.valid hinv A).length ≫
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion) :=
    smooth_3 h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) h_surj_9
      (boundary_chain_full_length T h.valid hinv A) (boundary_chain_full_length T h.valid hinv A).length le_rfl
  have h_regularity := regularity_from_valid_data h_nonzero_points_sum P T h
  have boundary_chain_step := boundary_chain_ideal_sheaf_data_step h_nonzero_points_sum
    (atlas_tower_lift_construction.atlas_chart_object T h.valid) h_surj_9 comap_witness (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)
    h_regularity (boundary_chain_full_length T h.valid hinv A) (boundary_chain_full_length T h.valid hinv A).length le_rfl
  have iterate_sheaf_property : divisor_cover_construction.iterate_ideal_sheaf_along_sequence (boundary_chain_full_length T h.valid hinv A)
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid) (boundary_chain_full_length T h.valid hinv A).length
      = divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid) :=
    (divisor_cover_construction.final_ideal_sheaf_data_unfold _ _).symm
  have covering_cond : ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.atlas_chart_object T h.valid).base
      ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
      ((boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length)
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult
      (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)) :=
    relation_transport_eq
      ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
      ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
      h_locally_finite_type_7 h_locally_finite_type_7 rfl rfl iterate_sheaf_property rfl boundary_chain_step
  obtain ⟨_, hV2, hP2, _, _, _⟩ := main_existence_finite_type_tower h_nonzero_points_sum hinv P hmono A B hspec T h
  have hV' : (finite_type_extension T h.valid hinv A hft).good_hypotheses := hV2
  have hP' : P (finite_type_extension T h.valid hinv A hft).dim := hP2
  have h_locally_finite_type_8 : LocallyOfFiniteType (finite_type_extension T h.valid hinv A hft).stratum_inclusion := by
    rw [atlas_tower_lift_construction.extend_scheme_base_eq]; exact hft
  have h_char_zero_base : CharZero (finite_type_extension T h.valid hinv A hft).base := hV'.charZero
  have psi_maps_into_b : (finite_type_extension T h.valid hinv A hft).multiplicity_bound_torsion_data_pullback_tower :=
    stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) h_surj_9 local_smoothness comap_witness
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length hV'
  have h_intro_var2 : (finite_type_extension T h.valid hinv A hft).finite_type_multiplicity_condition h_locally_finite_type_8 :=
    stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) h_surj_9 local_smoothness comap_witness
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length hV'
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : (finite_type_extension T h.valid hinv A hft).boundary
      = divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)
        :: List.drop (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
            ((boundary_chain_full_length T h.valid hinv A).boundary
              (boundary_chain_full_length T h.valid hinv A).length) :=
    atlas_tower_lift_construction.extend_scheme_boundary_eq _ _ _ _ _
  have h_stalk_index : 0 < (finite_type_extension T h.valid hinv A hft).boundary.length := by
    rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; simp
  obtain ⟨D, b, h_smooth_7, hD0, hdc_2, h_discriminant_bound_4, h_bound_cond, h_bound_48, h_last_obtain_2⟩ :=
    (hspec 0).shape (finite_type_extension T h.valid hinv A hft) hV' hP' psi_maps_into_b h_intro_var2 h_stalk_index
  have h_mu_bound_2 : ideal_sheaf_smooth_resolution.factorial_times_lcm (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult
      = (finite_type_extension T h.valid hinv A hft).mult :=
    (atlas_tower_lift_construction.extend_scheme_mult_eq _ _ _ _ _).symm
  have pair_eq_p : ((boundary_chain_full_length T h.valid hinv A).proj
      (boundary_chain_full_length T h.valid hinv A).length ≫
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
      = (finite_type_extension T h.valid hinv A hft).stratum_inclusion :=
    (atlas_tower_lift_construction.extend_scheme_base_eq _ _ _ _ _).symm
  have htm : ideal_sheaf_smooth_resolution.factorial_times_lcm (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult = 1 := by
    rw [hS1]; exact ideal_sheaf_smooth_resolution.factorial_times_lcm_one_eq_one
  have h_mult_eq_one : (finite_type_extension T h.valid hinv A hft).mult = 1 := h_mu_bound_2.symm.trans htm
  have h_intro_var_4 : (finite_type_extension T h.valid hinv A hft).ideal
      = stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction (atlas_tower_lift_construction.atlas_chart_object T h.valid)
        (boundary_chain_full_length T h.valid hinv A) hft :=
    stratification_lift_construction.blowup_ideal_eq_target _ _ hft _ _
  have terminal_ideal_data : stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction (atlas_tower_lift_construction.atlas_chart_object T h.valid)
        (boundary_chain_full_length T h.valid hinv A) hft
      = ideal_sheaf_smooth_resolution.optimal_ideal_sheaf (atlas_tower_lift_construction.atlas_chart_object T h.valid).base
        ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
        ((boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length)
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult :=
    stratification_lift_construction.terminal_ideal_sheaf_data_unfold _ _ hft
  have h_ideal_ext : (finite_type_extension T h.valid hinv A hft).ideal
      = (boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length :=
    (h_intro_var_4.trans terminal_ideal_data).trans
      (iterate_one_is_identity
        ((boundary_chain_full_length T h.valid hinv A).proj
          (boundary_chain_full_length T h.valid hinv A).length ≫
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
        h_locally_finite_type_7
        ((boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length)
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult hS1)
  have h_finite_type_extension : ∀ x : ↥(finite_type_extension T h.valid hinv A hft).scheme,
      ideal_sheaf_order (finite_type_extension T h.valid hinv A hft).ideal x
        ≤ (((finite_type_extension T h.valid hinv A hft).mult : ℕ) : ℕ∞) :=
    (torsion_data.multiplicity_bound_iff _).1 psi_maps_into_b
  have add_order_eq_n : ∀ x : ↥((boundary_chain_full_length T h.valid hinv A).obj
      (boundary_chain_full_length T h.valid hinv A).length),
      ideal_sheaf_order ((boundary_chain_full_length T h.valid hinv A).ideal
        (boundary_chain_full_length T h.valid hinv A).length) x
        ≤ (((atlas_tower_lift_construction.atlas_chart_object T h.valid).mult : ℕ) : ℕ∞) :=
    stratification_lift_construction.ideal_bound_preserved_along_sequence h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) h_surj_9 comap_witness
      (boundary_chain_full_length T h.valid hinv A)
  have key := transfer_ideal_property_stratification_ideal_multiplicity h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid).base
    ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
    ((boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length)
    (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult local_smoothness add_order_eq_n
    (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)) covering_cond
  have h_local_covering : ideal_sheaf_local_covering_condition (finite_type_extension T h.valid hinv A hft).base
      (finite_type_extension T h.valid hinv A hft).stratum_inclusion
      (finite_type_extension T h.valid hinv A hft).ideal
      (finite_type_extension T h.valid hinv A hft).mult
      (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)) :=
    relation_transport_eq
      ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
      (finite_type_extension T h.valid hinv A hft).stratum_inclusion h_locally_finite_type_7 h_locally_finite_type_8 pair_eq_p
      (h_intro_var_4.trans terminal_ideal_data).symm rfl h_mu_bound_2 key
  have scheme_noetherian_2 : ∀ t, t ≤ (A 0 (finite_type_extension T h.valid hinv A hft)).length →
      IsLocallyNoetherian ((scheme_tower.to_diagram
        (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).obj t) := fun t ht =>
    locally_noetherian_after_construction h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) h_surj_9
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length hV'
      (A 0 (finite_type_extension T h.valid hinv A hft)) t ht
  have corollary_Q : (finite_type_extension T h.valid hinv A hft).boundary.get ⟨0, h_stalk_index⟩
      = divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid) :=
    list_get_zero_eq_head _ _ _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_stalk_index
  have hi' : i ≤ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (A 0 (finite_type_extension T h.valid hinv A hft))).length := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved]
    exact le_of_lt hi
  have hK0 : D 0 = (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)).comap
      (A 0 (finite_type_extension T h.valid hinv A hft)).isoZero.hom :=
    hD0.trans (congrArg (fun J => J.comap
      (A 0 (finite_type_extension T h.valid hinv A hft)).isoZero.hom) corollary_Q)
  have forall_lt_length : ∀ t < (A 0 (finite_type_extension T h.valid hinv A hft)).length,
      D (t + 1) = ideal_sheaf_data_ker_of_morphism ((A 0 (finite_type_extension T h.valid hinv A hft)).blowup_sequence_step t)
          ((A 0 (finite_type_extension T h.valid hinv A hft)).center t) (D t)
        ∨ D (t + 1) = (D t).comap
          ((A 0 (finite_type_extension T h.valid hinv A hft)).blowup_sequence_step t) := by
    intro t threshold_hyp
    by_cases hbc : b = true ∧ t = 0
    · obtain ⟨hbt, height_of_finite_family_nonneg⟩ := hbc
      subst height_of_finite_family_nonneg
      exact Or.inr (h_discriminant_bound_4 hbt).2.2
    · exact Or.inl (h_bound_cond t threshold_hyp hbc)
  have h_support_cast : (↑((A 0 (finite_type_extension T h.valid hinv A hft)).ideal i).support :
        Set ↥((A 0 (finite_type_extension T h.valid hinv A hft)).blowup_sequence_term i))
      ⊆ ↑(D i).support := by
    intro x hx
    have h1 := support_subset_smooth_center h_nonzero_points_sum (finite_type_extension T h.valid hinv A hft) hV'
      h_finite_type_extension h_mult_eq_one
      (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)) h_local_covering
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (A 0 (finite_type_extension T h.valid hinv A hft))) i hi'
      (locally_of_finite_type_2 h_nonzero_points_sum (finite_type_extension T h.valid hinv A hft) hV'
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (A 0 (finite_type_extension T h.valid hinv A hft))) i hi')
      (smooth_3 h_nonzero_points_sum (finite_type_extension T h.valid hinv A hft) hV'
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (A 0 (finite_type_extension T h.valid hinv A hft))) i hi')
      h_char_zero_base hx
    exact scheme_tower.support_subset_noetherian
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (A 0 (finite_type_extension T h.valid hinv A hft))).toscheme_tower
      scheme_noetherian_2
      (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)) D hK0 forall_lt_length i hi' h1
  have diagram_commutes : (scheme_tower.to_diagram
      (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
      ((boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length)
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult i
      = (A 0 (finite_type_extension T h.valid hinv A hft)).ideal i :=
    ideal_list_nth_eq (A 0 (finite_type_extension T h.valid hinv A hft))
      ((boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length)
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult h_ideal_ext.symm (hS1.trans h_mult_eq_one.symm) i (le_of_lt hi)
  have h_stratification_seq : (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
        (boundary_chain_full_length T h.valid hinv A) hft
        [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
        (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
      ((boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length)
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult i
      = (A 0 (finite_type_extension T h.valid hinv A hft)).ideal i := diagram_commutes
  have h_atlas_seq : (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
      (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).ideal i
      = (A 0 (finite_type_extension T h.valid hinv A hft)).ideal i :=
    (deformation_data_ideal_sheaf_smooth_resolution.chain_ideal_extraction
      (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
        (boundary_chain_full_length T h.valid hinv A) hft
        [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
        (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds) i (le_of_lt hi)).symm.trans h_stratification_seq
  have fiber_product_construction : ((extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
      (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).tower_step_to_data i).ideal
      = (A 0 (finite_type_extension T h.valid hinv A hft)).ideal i :=
    (deformation_data_ideal_sheaf_smooth_resolution.tower_step_to_data_ideal
      (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
        (boundary_chain_full_length T h.valid hinv A) hft
        [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
        (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds) i).trans h_atlas_seq
  have stratification : (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
      (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).center i
      = (A 0 (finite_type_extension T h.valid hinv A hft)).center i :=
    scheme_tower.shift_center_eq_original_center (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence i
  have hce : ((extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
      (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).tower_step_to_data i).center
      = (A 0 (finite_type_extension T h.valid hinv A hft)).center i :=
    (deformation_data_ideal_sheaf_smooth_resolution.tower_step_to_data_center
      (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
        (boundary_chain_full_length T h.valid hinv A) hft
        [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
        (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds) i).trans stratification
  have h_stratification_seq_3 : (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
      (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).proj i
      = (A 0 (finite_type_extension T h.valid hinv A hft)).stratum_inclusion i :=
    scheme_tower.shift_proj_eq_original_proj (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence i
  have h_stratification_seq_2 : ((extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
      (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).tower_step_to_data i).stratum_inclusion
      = tower_with_ideal_data.composed_projection (A 0 (finite_type_extension T h.valid hinv A hft)) i :=
    ((deformation_data_ideal_sheaf_smooth_resolution.tower_step_to_data_morphism
      (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
        (boundary_chain_full_length T h.valid hinv A) hft
        [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
        (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds) i).trans
      (congrArg (fun f => f ≫ ((boundary_chain_full_length T h.valid hinv A).proj
        (boundary_chain_full_length T h.valid hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)) h_stratification_seq_3)).trans
      ((congrArg (fun g => (A 0 (finite_type_extension T h.valid hinv A hft)).stratum_inclusion i ≫ g)
            pair_eq_p).trans
        (tower_with_ideal_data.composed_projection_unfold (A 0 (finite_type_extension T h.valid hinv A hft)) i).symm)
  have prod_in_weight_submodule : (A 0 (finite_type_extension T h.valid hinv A hft)).boundary i
      = (scheme_tower.to_diagram (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).iterated_boundary_list
          (finite_type_extension T h.valid hinv A hft).boundary i :=
    (deformation_data_ideal_sheaf_smooth_resolution.extended_chain_boundary_extraction (A 0 (finite_type_extension T h.valid hinv A hft)) i
      (le_of_lt hi)).symm
  have h_scheme_tower_diagram : (scheme_tower.to_diagram
        (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).iterated_boundary_list
        (finite_type_extension T h.valid hinv A hft).boundary i
      = (scheme_tower.to_diagram (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).iterated_boundary_list
          (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
            (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)
            :: List.drop (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
              ((boundary_chain_full_length T h.valid hinv A).boundary
                (boundary_chain_full_length T h.valid hinv A).length)) i :=
    congrArg (fun E => (scheme_tower.to_diagram
      (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).iterated_boundary_list E i) homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have h_tower_diagram : (scheme_tower.to_diagram
        (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).iterated_boundary_list
        (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)
          :: List.drop (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
            ((boundary_chain_full_length T h.valid hinv A).boundary
              (boundary_chain_full_length T h.valid hinv A).length)) i
      = (scheme_tower.to_diagram
          (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).image_indices i
          (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
            (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid))
        :: (scheme_tower.to_diagram (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).iterated_boundary_list
            (List.drop (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
              ((boundary_chain_full_length T h.valid hinv A).boundary
                (boundary_chain_full_length T h.valid hinv A).length)) i :=
    scheme_tower.pullback_ideal_sheaf_data_cons _ _ _ i
  have h_tower_morphism : (scheme_tower.to_diagram
        (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).iterated_boundary_list
        (List.drop (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
          ((boundary_chain_full_length T h.valid hinv A).boundary
            (boundary_chain_full_length T h.valid hinv A).length)) i
      = List.map ((scheme_tower.to_diagram
            (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).image_indices i)
          (List.drop (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
            ((boundary_chain_full_length T h.valid hinv A).boundary
              (boundary_chain_full_length T h.valid hinv A).length))
        ++ (scheme_tower.to_diagram
            (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).iterated_boundary_list [] i :=
    scheme_tower.decomposition_tower_diagram_isomorphism _ _ i
  have boundary_at_i : (A 0 (finite_type_extension T h.valid hinv A hft)).boundary i
      = (scheme_tower.to_diagram
          (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).image_indices i
          (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
            (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid))
        :: (List.map ((scheme_tower.to_diagram
              (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).image_indices i)
            (List.drop (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
              ((boundary_chain_full_length T h.valid hinv A).boundary
                (boundary_chain_full_length T h.valid hinv A).length))
          ++ (scheme_tower.to_diagram
              (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).iterated_boundary_list [] i) :=
    (prod_in_weight_submodule.trans h_scheme_tower_diagram).trans (h_tower_diagram.trans (congrArg (fun l =>
      (scheme_tower.to_diagram (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).image_indices i
        (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)) :: l) h_tower_morphism))
  have hRb : (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
      (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).boundary i
      = List.map ((scheme_tower.to_diagram
            (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).image_indices i)
          ((boundary_chain_full_length T h.valid hinv A).boundary
            (boundary_chain_full_length T h.valid hinv A).length)
        ++ (scheme_tower.to_diagram
            (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).iterated_boundary_list [] i :=
    (deformation_data_ideal_sheaf_smooth_resolution.chain_boundary_extraction
      (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
        (boundary_chain_full_length T h.valid hinv A) hft
        [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
        (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds) i (le_of_lt hi)).symm.trans
      (scheme_tower.decomposition_tower_diagram_isomorphism
        (scheme_tower.to_diagram (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence)
        ((boundary_chain_full_length T h.valid hinv A).boundary
          (boundary_chain_full_length T h.valid hinv A).length) i)
  have boundary_support_union_2 : tower_with_ideal_data.boundary_support_union_excluding
      (A 0 (finite_type_extension T h.valid hinv A hft)) 0 i
      ⊆ ((extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
          (boundary_chain_full_length T h.valid hinv A) hft
          [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
            (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
          (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).tower_step_to_data i).boundary_support_set_isovariant_data_transport := by
    intro x hx
    obtain ⟨idx, hidx, hxs⟩ :=
      (tower_with_ideal_data.mem_boundary_support_excluding_iff
        (A 0 (finite_type_extension T h.valid hinv A hft)) 0 i x).1 hx
    have hmem := list_get_nonzero_mem_tail _ _ _ boundary_at_i idx hidx
    have pair_in_set : ((A 0 (finite_type_extension T h.valid hinv A hft)).boundary i).get idx
        ∈ (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
            (boundary_chain_full_length T h.valid hinv A) hft
            [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
              (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
            (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
            (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).boundary i := by
      rw [hRb]
      rcases List.mem_append.1 hmem with h1 | h2
      · obtain ⟨y, hy, hfy⟩ := List.mem_map.1 h1
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨y, List.mem_of_mem_drop hy, hfy⟩))
      · exact List.mem_append.2 (Or.inr h2)
    exact boundary_support_membership _ i _ pair_in_set x hxs
  have log_bound_2 : ideal_sheaf_relation_aux ((A 0 (finite_type_extension T h.valid hinv A hft)).blowup_sequence_term i)
      (tower_with_ideal_data.composed_projection (A 0 (finite_type_extension T h.valid hinv A hft)) i)
      ((A 0 (finite_type_extension T h.valid hinv A hft)).ideal i) 1
      ((extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
          (boundary_chain_full_length T h.valid hinv A) hft
          [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
            (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
          (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds).tower_step_to_data i).boundary_support_set_isovariant_data_transport
      ((A 0 (finite_type_extension T h.valid hinv A hft)).center i) := by
    refine construction_ideal_sheaf_smooth_resolution (hopen (finite_type_extension T h.valid hinv A hft).base) _ _ _ _ (D i)
      (h_smooth_7 i (le_of_lt hi)) h_support_cast (hdc_2 i hi) ?_
    by_cases hbc : b = true ∧ i = 0
    · left
      obtain ⟨hbt, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hbc
      subst kernel_preservation_bounded_height_polynomials_and_eigenform_exi
      exact (h_discriminant_bound_4 hbt).2.1
    · right
      obtain ⟨J, case_split, param_ineq_result, height_sum_bound_3⟩ := h_last_obtain_2 i hi hbc
      refine ⟨J, case_split, ?_, ?_⟩
      · intro x hxm
        exact param_ineq_result x (fun hc => hxm (boundary_support_union_2 hc))
      · exact ideal_sheaf_mem_enlarge (Set.preimage_mono boundary_support_union_2)
          (relation_respects_eq_ideal_sheaf_smooth_resolution_3 h_mult_eq_one height_sum_bound_3)
  exact respects_equality_ideal_sheaf_smooth_resolution_7 h_stratification_seq_2.symm fiber_product_construction.symm hce.symm log_bound_2

theorem stepwise_from_tower (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hopen : ∀ (k : Type u) [Field k], ideal_sheaf_open_immersion_class k)
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T) (h_nonzero_conductor : T.mult = 1) (t : ℕ)
    (ht : t <
      (atlas_tower_lift_construction.pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T)).length) :
    ideal_sheaf_relation_aux
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv
        (blowup_boundary_convergence.constant_family_selector A T)).to_ideal_sheaf_data.blowup_sequence_term t)
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv
          (blowup_boundary_convergence.constant_family_selector A T)).to_ideal_sheaf_data.stratum_inclusion t ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv
        (blowup_boundary_convergence.constant_family_selector A T)).to_ideal_sheaf_data.ideal t) 1
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv
        (blowup_boundary_convergence.constant_family_selector A T)).to_ideal_sheaf_data.boundary_support_union t)
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv
        (blowup_boundary_convergence.constant_family_selector A T)).to_ideal_sheaf_data.center t) :=
  goodness_of_resolution_step h_nonzero_points_sum hinv P hmono A B hspec T h
    (main_resolution_mult_one h_nonzero_points_sum hopen hinv P hmono A B hspec T h h_nonzero_conductor) h_nonzero_conductor t ht

end stratification_ideal_multiplicity

end ideal_sheaf_smooth_resolution

end
