import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.stalk_ideal_germ
import Background.scheme_tower_limits
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_conditions
import Background.ideal_sheaf_conditions_2
import Background.divisor_cover_construction
import Background.ideal_sheaf_vanishing_transfer
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.tower_morphism_descent
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

private theorem multiplicity_eq {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ μ' : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : μ = μ')
    (c : ideal_sheaf_relation_aux W p N μ Mem Z) : ideal_sheaf_relation_aux W p N μ' Mem Z := by
  subst h
  exact c

private theorem morphism_eq {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : p = p')
    (c : ideal_sheaf_relation_aux W p N μ Mem Z) : ideal_sheaf_relation_aux W p' N μ Mem Z := by
  subst h
  exact c

private theorem boundary_union_support_decomposition {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : tower_with_ideal_data p I m E) (t : ℕ) :
    tower_with_ideal_data.boundary_support_union s t
      = ⋃ D ∈ s.boundary t, (↑D.support : Set ↥(s.blowup_sequence_term t)) := by
  ext x
  rw [tower_with_ideal_data.mem_boundary_support_iff]
  constructor
  · rintro ⟨D, hD, hx⟩
    exact Set.mem_iUnion₂.2 ⟨D, hD, hx⟩
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hx⟩

private theorem boundary_compatibility_with_flat_pullback {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : scheme_tower X}
    (hf : AlgebraicGeometry.Flat g)
    (s : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : morphism_of_tower_data g s.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (h_det_nonzero : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (aeval_cone_gen_resultant : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (i : ℕ) (hi : i ≤ s.length) :
    s.boundary i = List.map (fun A => A.comap (s.pullback_map_x D i hi)) (d.iterated_boundary_list E i) := by
  have := hf
  exact deformation_data_ideal_sheaf_smooth_resolution.boundary_eq_map_comap s D h_det_nonzero aeval_cone_gen_resultant i hi

private theorem pullback_morphism_surjective {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : scheme_tower X}
    (hf : AlgebraicGeometry.Flat g) (hs : AlgebraicGeometry.Surjective g)
    (s : deformation_data_ideal_sheaf_smooth_resolution q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : morphism_of_tower_data g s.to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike)
    (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Surjective (s.pullback_map_x D i hi) := by
  have := hf
  have := hs
  exact deformation_data_ideal_sheaf_smooth_resolution.pullback_map_surjective s D i hi

theorem comap_union_support_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (l : List Y.IdealSheafData) :
    (⋃ J ∈ l.map (fun D => D.comap f), (↑J.support : Set ↥X)) =
      (⇑f) ⁻¹' (⋃ J ∈ l, (↑J.support : Set ↥Y)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, left_kernel_of_one_minus_eps, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 left_kernel_of_one_minus_eps
    exact Set.mem_preimage.2 (Set.mem_iUnion₂.2
      ⟨D, hD, (AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff ..).mp hx⟩)
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 (Set.mem_preimage.1 hx)
    exact Set.mem_iUnion₂.2
      ⟨D.comap f, List.mem_map.2 ⟨D, hD, rfl⟩,
        (AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff ..).mpr hx⟩

namespace blowup_boundary_convergence

private theorem monotone_in_list {X : Scheme.{u}} (d : scheme_tower X)
    (E E' : List X.IdealSheafData) (h_idempotent : ∀ D ∈ E, D ∈ E') :
    ∀ (t : ℕ) (D : (d.obj t).IdealSheafData), D ∈ d.iterated_boundary_list E t → D ∈ d.iterated_boundary_list E' t := by
  intro t
  induction t with
  | zero =>
      intro D hD
      rw [scheme_tower.iterated_boundary_list_zero] at hD ⊢
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hD
      exact List.mem_map.2 ⟨A, h_idempotent A hA, rfl⟩
  | succ t ih =>
      intro D hD
      rw [scheme_tower.iterated_boundary_list_succ] at hD ⊢
      rcases List.mem_append.1 hD with hmem | hmem
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hmem
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨A, ih A hA, rfl⟩))
      · exact List.mem_append.2 (Or.inr hmem)

theorem boundary_membership_via (T : torsion_data.{u}) (d : scheme_tower T.scheme) (t : ℕ)
    (D : (d.obj t).IdealSheafData)
    (hD : D ∈ d.iterated_boundary_list (divisor_cover_construction.remove_top_boundary T).boundary t) :
    D ∈ d.iterated_boundary_list T.boundary t := by
  refine monotone_in_list d _ _ ?_ t D hD
  intro A hA
  rw [divisor_cover_construction.remove_top_boundary_boundary_eq] at hA
  exact (List.mem_filter.1 hA).1

section

variable (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
  (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})

theorem holds_for_trivial_multiplicity (h_nonzero_points_sum : inductive_hypothesis_for_resolution hinv P A) (hd : resolution_inductive_statement hinv P A B)
    (T : torsion_data.{u}) (h : valid_induction_hypothesis P T) (house_one_le_one_house_function_and_theta_polynomials : T.mult = 1)
    (d : scheme_tower T.scheme)
    (main_conjunction_third_group_holds : d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary)
    (hpb : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
      (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_sphereLike d.to_sphereLike)
    (t : ℕ) (ht : t < d.length) :
    ideal_sheaf_relation_aux ((d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data.blowup_sequence_term t)
      (tower_with_ideal_data.composed_projection
        (d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data t)
      ((d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data.ideal t)
      T.mult
      (tower_with_ideal_data.boundary_support_union
        (d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data t)
      ((d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data.center t) := by
  classical
  have homogeneous_lift_valuation_coefficient_matrix_encoding := hd.inductive_step_2 T h
  have surjectivity_from_divisor := hd.surjectivity_from_divisor_existence T h
  have h_ideal_sup : atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid = T.ideal :=
    hd.mult_one_case T h.valid house_one_le_one_house_function_and_theta_polynomials
  have hmul : atlas_tower_lift_construction.multiplicity_index T = T.mult := by
    show factorial_times_lcm T.mult = T.mult
    rw [house_one_le_one_house_function_and_theta_polynomials]
    exact factorial_times_lcm_one_eq_one
  have h_nonvanishing_2 : morphism_of_tower_data (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
      (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.toblowup_sequence
      d.to_sphereLike := hpb.of_exists_comp
  have hlen : (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).length = d.length :=
    deformation_data_ideal_sheaf_smooth_resolution.length_eq_of_descent _ h_nonvanishing_2
  have htu : t ≤ (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).length := by omega
  have t_lt_length : t < (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).length := by omega
  have hN := hd.resolution_inductive_stmt T h d hpb
  have log_height_division_bound : ∀ i < d.length, ∃ B',
      ideal_sheaf_data_comap (d.map i) (d.center i) ^ (atlas_tower_lift_construction.multiplicity_index T) * B' =
        (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution (atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid) (atlas_tower_lift_construction.multiplicity_index T) i).comap
          (d.map i) := by
    rw [h_ideal_sup, hmul]
    exact main_conjunction_third_group_holds.1
  have fiber_product_construction := deformation_data_ideal_sheaf_smooth_resolution.ideal_eq_comap
    (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)) h_nonvanishing_2 log_height_division_bound t htu
  have h_val_ideal := deformation_data_ideal_sheaf_smooth_resolution.center_eq_comap
    (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)) h_nonvanishing_2 t t_lt_length
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := boundary_compatibility_with_flat_pullback homogeneous_lift_valuation_coefficient_matrix_encoding
    (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)) h_nonvanishing_2 hN.1 hN.2 t htu
  have second_component_3 := tower_limit_pullback (atlas_tower_lift_construction.atlas_transition_morphism T h.valid)
    (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.toblowup_sequence d.to_sphereLike
    (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.toblowup_sequence.length
    (fun i hi => h_nonvanishing_2.comp i hi) h_nonvanishing_2.comp_zero (fun i hi => h_nonvanishing_2.pullback i hi) t
    (deformation_data_ideal_sheaf_smooth_resolution.length_le_underlying _ htu)
  have hw : (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.stratum_inclusion t ≫
      atlas_tower_lift_construction.atlas_transition_morphism T h.valid =
      h_nonvanishing_2.comp t (deformation_data_ideal_sheaf_smooth_resolution.length_le_underlying _ htu) ≫ d.proj t := by
    rw [← scheme_tower.to_sphereLike_proj]
    exact second_component_3.w.symm
  have hw' : (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.stratum_inclusion t ≫
      atlas_tower_lift_construction.atlas_transition_morphism T h.valid =
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).pullback_map_x h_nonvanishing_2 t htu) ≫
        d.proj t := hw
  have hcs := atlas_tower_lift_construction.atlas_chart_structure_map T h.valid
  have e1 : (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.stratum_inclusion t ≫
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion =
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).pullback_map_x h_nonvanishing_2 t htu) ≫
        (d.proj t ≫ T.stratum_inclusion) :=
    (congrArg (fun φ =>
        (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.stratum_inclusion t ≫ φ)
        hcs).trans
      (((Category.assoc _ _ _).symm).trans
        ((congrArg (fun φ => φ ≫ T.stratum_inclusion) hw').trans (Category.assoc _ _ _)))
  have hci : d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution (atlas_tower_lift_construction.ideal_sup_weighted_product T h.valid)
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult t = d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult t := by
    rw [h_ideal_sup, atlas_tower_lift_construction.pullback_mult_simp, hmul]
  have e2 : (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.ideal t =
      (((d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data.ideal t).comap
        ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).pullback_map_x h_nonvanishing_2 t htu)) := by
    simp only [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq, scheme_tower.tower_object_ideal_eq]
    exact fiber_product_construction.trans (congrArg (fun J => J.comap
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).pullback_map_x h_nonvanishing_2 t htu)) hci)
  have eval_rename_sum_inr_eq_aeval_map : (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.center t =
      (((d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data.center t).comap
        ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).pullback_map_x h_nonvanishing_2 t htu)) := by
    simp only [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq, scheme_tower.tower_object_center_eq]
    exact h_val_ideal
  have bounded_rational_projection_with_lifting_main_implication_chains : tower_with_ideal_data.boundary_support_union
      (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data t =
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).pullback_map_x h_nonvanishing_2 t htu) ⁻¹'
        tower_with_ideal_data.boundary_support_union
          (d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data t := by
    simp only [boundary_union_support_decomposition, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq,
      scheme_tower.boundary_eq_computed_boundary]
    rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
    exact comap_union_support_preimage _ _
  have hp : tower_with_ideal_data.composed_projection
      (d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary main_conjunction_third_group_holds).to_ideal_sheaf_data t
      = d.proj t ≫ T.stratum_inclusion := by
    simp only [tower_with_ideal_data.composed_projection_unfold, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_proj_eq,
      scheme_tower.tower_object_proj_eq]
    rfl
  refine morphism_eq hp.symm ?_
  refine hd.resolution_stmt T.base
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).obj t) _ _
      ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).pullback_map_x h_nonvanishing_2 t htu) ?_ ?_
      _ _ _ _ ?_
  · exact hd.resolution_statement T h d h_nonvanishing_2 t htu
  · exact pullback_morphism_surjective homogeneous_lift_valuation_coefficient_matrix_encoding surjectivity_from_divisor
      (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)) h_nonvanishing_2 t htu
  · have hc : ideal_sheaf_relation_aux
        ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.blowup_sequence_term t)
        ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.stratum_inclusion t ≫
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
        ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.ideal t) 1
        (tower_with_ideal_data.boundary_support_union
          (atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data t)
        ((atlas_tower_lift_construction.pullback_state T h.valid hinv (constant_family_selector A T)).to_ideal_sheaf_data.center t) :=
      h_nonzero_points_sum.cert T h house_one_le_one_house_function_and_theta_polynomials t t_lt_length
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_with_lifting_main_implication_chains] at hc
    exact multiplicity_eq house_one_le_one_house_function_and_theta_polynomials.symm hc

theorem holds_for_general_multiplicity (h_nonzero_points_sum : inductive_hypothesis_for_resolution hinv P A) (hd : resolution_inductive_statement hinv P A B)
    (T : torsion_data.{u}) (fatou_component : T.good_hypotheses) (hdim : P T.dim)
    (add_order_eq_n : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (t : ℕ) (ht : t < (apply_inverse_to_family hinv A T).length) :
    ideal_sheaf_relation_aux ((apply_inverse_to_family hinv A T).blowup_sequence_term t)
      (tower_with_ideal_data.composed_projection (apply_inverse_to_family hinv A T) t)
      ((apply_inverse_to_family hinv A T).ideal t)
      T.mult
      (tower_with_ideal_data.boundary_support_union (apply_inverse_to_family hinv A T) t)
      ((apply_inverse_to_family hinv A T).center t) := by
  classical
  rcases Nat.lt_or_ge T.mult 2 with exponential_inverse_for_level_two | exponential_inverse_for_level_two
  · have house_one_le_one_house_function_and_theta_polynomials : T.mult = 1 := le_antisymm (by omega) fatou_component.one_le_mult
    by_cases hemp : ideal_sheaf_vanishing_set T.ideal T.mult = ∅
    · have h0 := empty_vanishing_implies_zero_length hinv P A T fatou_component hdim add_order_eq_n hemp
      omega
    · have hyp : valid_induction_hypothesis P T := ⟨hdim, add_order_eq_n, Set.nonempty_iff_ne_empty.2 hemp, fatou_component⟩
      obtain ⟨d, hm', h_factorization_16, heq⟩ := existence_of_diagram_with_factorization hinv P A B h_nonzero_points_sum hd T hyp
      have h_mult_eq_one_2 : (divisor_cover_construction.remove_top_boundary T).mult = 1 := by
        rw [divisor_cover_construction.remove_top_boundary_mult]; exact house_one_le_one_house_function_and_theta_polynomials
      have h_good_hypotheses_12 : valid_induction_hypothesis P (divisor_cover_construction.remove_top_boundary T) := hyp.remove_top_boundary hd
      have h_kernel_nonzero_5 := hd.tower_satisfies_condition_tower_step_data_construction (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12 d h_factorization_16
      have h_ideal_sup : atlas_tower_lift_construction.ideal_sup_weighted_product (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12.valid =
          (divisor_cover_construction.remove_top_boundary T).ideal :=
        hd.mult_one_case (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12.valid h_mult_eq_one_2
      have hmul : atlas_tower_lift_construction.multiplicity_index (divisor_cover_construction.remove_top_boundary T)
          = (divisor_cover_construction.remove_top_boundary T).mult := by
        show factorial_times_lcm (divisor_cover_construction.remove_top_boundary T).mult = (divisor_cover_construction.remove_top_boundary T).mult
        rw [h_mult_eq_one_2]
        exact factorial_times_lcm_one_eq_one
      rw [h_ideal_sup, hmul] at h_kernel_nonzero_5
      have threshold_hyp : t < d.length := by
        rw [heq] at ht
        rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq, scheme_tower.tower_object_length_eq] at ht
        exact ht
      have h_analytic_at_10 := holds_for_trivial_multiplicity hinv P A B h_nonzero_points_sum hd (divisor_cover_construction.remove_top_boundary T) h_good_hypotheses_12 h_mult_eq_one_2 d
        h_kernel_nonzero_5 h_factorization_16 t threshold_hyp
      have hsub : tower_with_ideal_data.boundary_support_union
          (d.build_tower_object (divisor_cover_construction.remove_top_boundary T).stratum_inclusion (divisor_cover_construction.remove_top_boundary T).ideal
            (divisor_cover_construction.remove_top_boundary T).mult (divisor_cover_construction.remove_top_boundary T).boundary h_kernel_nonzero_5).to_ideal_sheaf_data t ⊆
          tower_with_ideal_data.boundary_support_union
            (d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary hm').to_ideal_sheaf_data t := by
        simp only [boundary_union_support_decomposition, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq,
          scheme_tower.boundary_eq_computed_boundary]
        intro x hx
        obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨D, boundary_membership_via T d t D hD, hxD⟩
      have hfin := monotone_in_mem_v2 hsub h_analytic_at_10
      rw [heq]
      exact multiplicity_eq (divisor_cover_construction.remove_top_boundary_mult T) hfin
  · exact ideal_sheaf_relation_aux.ideal_sheaf_condition_via_multiplicity_bound _ _ _ _ _ _ exponential_inverse_for_level_two

end

end blowup_boundary_convergence

end ideal_sheaf_smooth_resolution
