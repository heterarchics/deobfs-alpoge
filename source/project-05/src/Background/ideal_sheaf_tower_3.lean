import Mathlib
import Background.pushforward_ideal_filtration
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.scheme_tower_limits
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.scheme_cover_splicing
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_pullback_tower
import Background.smooth_chain_reindex
import Background.divisor_cover_construction
import Background.ideal_sheaf_deriv_bound
import Background.resolution_singularity_inductive
import Background.tower_morphism_descent
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem comap_prod_distributes_over_list_map {X Y : Scheme.{u}} (q : X ⟶ Y) (AuxiliaryDataStructure : List Y.IdealSheafData) :
    (AuxiliaryDataStructure.map (fun A => A.comap q)).prod = AuxiliaryDataStructure.prod.comap q := by
  induction AuxiliaryDataStructure with
  | nil => simp
  | cons a L ih => simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, ih]

private theorem comap_map_composition_ideal_sheaf_smooth_resolution {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (l : List Z.IdealSheafData) :
    (l.map (fun A => A.comap h)).map (fun A => A.comap g) = l.map (fun A => A.comap (g ≫ h)) := by
  rw [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  simp

private theorem is_pullback_eq_index_cast {X Y Z : Scheme.{u}} (b : blowup_sequence X) {i j : ℕ}
    (h : i = j) {σ : Z ⟶ b.blowup_sequence_term i} {v : Z ⟶ Y} {g : Y ⟶ X}
    (hp : IsPullback σ v (b.stratum_inclusion i) g) :
    IsPullback (σ ≫ eqToHom (congrArg (fun n => b.blowup_sequence_term n) h)) v (b.stratum_inclusion j) g := by
  subst h
  simpa using hp

private theorem comap_distributes_over_append_drop {X Y : Scheme.{u}} (g : Y ⟶ X)
    (true_side_finset term_index_type : List X.IdealSheafData) (etale_coordinate_sections nested_bool_fin_sum_type : List Y.IdealSheafData) (keep : ℕ)
    (hE : etale_coordinate_sections = true_side_finset.map (fun A => A.comap g)) (hB : nested_bool_fin_sum_type = term_index_type.map (fun A => A.comap g)) :
    etale_coordinate_sections ++ nested_bool_fin_sum_type.drop keep = (true_side_finset ++ term_index_type.drop keep).map (fun A => A.comap g) := by
  subst hE
  subst hB
  rw [List.map_append, List.map_drop]

private theorem state_congruence {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData} (hI : I = I') (hm : m = m') (hE : E = E') :
    torsion_data.mk k X q I m E = torsion_data.mk k X q I' m' E' := by
  subst hI
  subst hm
  subst hE
  rfl

private theorem compatible_morphism_eq_subst {X' X : Scheme.{u}} {g g' : X' ⟶ X} (h : g = g')
    {t : blowup_sequence X'} {s : blowup_sequence X} (hd : morphism_respects_complexes g t s) :
    morphism_respects_complexes g' t s := by
  subst h
  exact hd

private theorem tower_field_transport {T T' : torsion_data.{u}} (h : T = T') (boolean_component_weight : T'.good_hypotheses) :
    T.good_hypotheses := by
  subst h
  exact boolean_component_weight

private theorem tower_dim_transport (P : ℕ → Prop) {T T' : torsion_data.{u}} (h : T = T')
    (hp : P T'.dim) : P T.dim := by
  subst h
  exact hp

private theorem tower_property_transport {T T' : torsion_data.{u}} (h : T = T')
    (ho : T'.multiplicity_bound_torsion_data_pullback_tower) : T.multiplicity_bound_torsion_data_pullback_tower := by
  subst h
  exact ho

private theorem tower_boundary_length_transport {T T' : torsion_data.{u}} (h : T = T') {j : ℕ}
    (hj : j < T'.boundary.length) : j < T.boundary.length := by
  subst h
  exact hj

private theorem tower_locally_finite_type_transport {T T' : torsion_data.{u}} (h : T = T')
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion)
    (h_intro_bound_2 : AlgebraicGeometry.LocallyOfFiniteType T'.stratum_inclusion)
    (hd : T'.finite_type_multiplicity_condition h_intro_bound_2) : T.finite_type_multiplicity_condition hft := by
  subst h
  exact hd

private theorem tower_compatible_morphism_transport (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    {T T' : torsion_data.{u}} (h : T = T')
    {X : Scheme.{u}} {B : blowup_sequence X} {φ : T.scheme ⟶ X} {φ' : T'.scheme ⟶ X} (hφ : HEq φ φ')
    (hd : morphism_respects_complexes φ (A T).toblowup_sequence B) :
    morphism_respects_complexes φ' (A T').toblowup_sequence B := by
  subst h
  cases hφ
  exact hd

private def tower_compatible_eq_subst {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : blowup_sequence X'} {s s' : blowup_sequence X} (ht : t = t') (hs : s = s')
    (D : morphism_of_tower_data g t s) : morphism_of_tower_data g t' s' := by
  subst ht
  subst hs
  exact D

private theorem tower_compatible_eq_subst_morphism {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    {a b : deformation_data_ideal_sheaf_smooth_resolution p I m E} {a' b' : deformation_data_ideal_sheaf_smooth_resolution p' I' m' E'}
    (ha : a = b) (ha' : a' = b')
    (H : morphism_respects_complexes g a'.to_ideal_sheaf_data.toblowup_sequence a.to_ideal_sheaf_data.toblowup_sequence) :
    morphism_respects_complexes g b'.to_ideal_sheaf_data.toblowup_sequence b.to_ideal_sheaf_data.toblowup_sequence := by
  subst ha
  subst ha'
  exact H

def derivative_comap_commutes : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    (X Y : Scheme.{u}) (ideal_comap_inl : X ⟶ Spec (CommRingCat.of k)) (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth ideal_comap_inl] [AlgebraicGeometry.LocallyOfFiniteType ideal_comap_inl]
    [AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma] [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (q : Y ⟶ X),
    IsPullback q indexed_family_pullback_along_sigma ideal_comap_inl (spec_map_of_field_hom k L f) →
      ∀ (r : ℕ) (I : X.IdealSheafData),
        iterated_integral_closure L indexed_family_pullback_along_sigma r (I.comap q) = (iterated_integral_closure k ideal_comap_inl r I).comap q

theorem derivative_comap_from_hypothesis (hderiv : derivative_comap_commutes.{u})
    (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    {X Y : Scheme.{u}} (ideal_comap_inl : X ⟶ Spec (CommRingCat.of k)) (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth ideal_comap_inl] [AlgebraicGeometry.LocallyOfFiniteType ideal_comap_inl]
    [AlgebraicGeometry.Smooth indexed_family_pullback_along_sigma] [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    (q : Y ⟶ X) (hq : IsPullback q indexed_family_pullback_along_sigma ideal_comap_inl (spec_map_of_field_hom k L f))
    (I : X.IdealSheafData) (m : ℕ) :
    optimal_ideal_sheaf L indexed_family_pullback_along_sigma (I.comap q) m = (optimal_ideal_sheaf k ideal_comap_inl I m).comap q := by
  rw [optimal_ideal_sheaf_unfold, optimal_ideal_sheaf_unfold, mul_ideal_eq_sup_prod, mul_ideal_eq_sup_prod, Scheme.IdealSheafData.comap_iSup_x]
  refine iSup_congr fun c => ?_
  rw [← comap_prod_distributes_over_list_map q, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  simp [Function.comp_apply, hderiv k L f X Y ideal_comap_inl indexed_family_pullback_along_sigma q hq r I,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]

namespace deformation_data_ideal_sheaf_smooth_resolution

theorem compatibility_of_compatible_pairs_under_morphism {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (u : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (s' : deformation_data_ideal_sheaf_smooth_resolution p' I' m' E')
    (u' : deformation_data_ideal_sheaf_smooth_resolution (s'.proj s'.length ≫ p') (s'.ideal s'.length) m'
      (s'.boundary s'.length))
    (hinv : ideal_sheaf_data_compat_class.{u})
    (D : morphism_of_tower_data g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (D' : morphism_of_tower_data D.top_stratum_inclusion u'.to_ideal_sheaf_data.toblowup_sequence u.to_ideal_sheaf_data.toblowup_sequence) :
    morphism_respects_complexes g ((s'.build_combined_tower u' hinv).to_ideal_sheaf_data.toblowup_sequence)
      ((s.build_combined_tower u hinv).to_ideal_sheaf_data.toblowup_sequence) :=
  ideal_sheaf_smooth_resolution.composite_tower_morphism_field (g := g) s.toscheme_tower u.toscheme_tower s'.toscheme_tower
    u'.toscheme_tower D D'

end deformation_data_ideal_sheaf_smooth_resolution

namespace stratification_lift_construction

variable (S : torsion_data.{u}) (L : Type u) [Field L] (f : S.base →+* L)
  (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
  (t : deformation_data_ideal_sheaf_smooth_resolution (S.base_change_along_field_ext L f).stratum_inclusion (S.base_change_along_field_ext L f).ideal
      (S.base_change_along_field_ext L f).mult (S.base_change_along_field_ext L f).boundary)

theorem equal_length_under_compatible_morphism
    (D : morphism_of_tower_data (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence) :
    t.length = s.length := by
  have h : t.to_ideal_sheaf_data.length = s.to_ideal_sheaf_data.length := D.length_eq
  rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq] at h
  exact h

noncomputable def terminal_morphism_of_compatible_pair
    (D : morphism_of_tower_data (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence) :
    t.obj t.length ⟶ s.obj s.length :=
  D.top_stratum_inclusion

theorem terminal_morphism_eq_underlying
    (D : morphism_of_tower_data (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence) :
    terminal_morphism_of_compatible_pair S L f s t D = D.top_stratum_inclusion := rfl

@[reducible] noncomputable def comap_ideal_data_list
    (D : morphism_of_tower_data (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (AuxiliaryDataStructure : List (s.obj s.length).IdealSheafData) : List (t.obj t.length).IdealSheafData :=
  AuxiliaryDataStructure.map (fun A => A.comap (terminal_morphism_of_compatible_pair S L f s t D))

theorem existence_of_compatible_stratification_lift
    (D : morphism_of_tower_data (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    [CharZero L]
    [AlgebraicGeometry.Flat (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))]
    (hderiv : derivative_comap_commutes.{u}) (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (positive_dot_set : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ)
    (hspec : boundary_step_inductive_hypothesis P j (A j) positive_dot_set)
    (T T' : torsion_data.{u})
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.base_change_along_field_ext L f).stratum_inclusion))
    (hV : S.good_hypotheses) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_family_bound : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (S.base_change_along_field_ext L f).good_hypotheses)
    (h_comap_bound : ∀ x : ↥(S.base_change_along_field_ext L f).scheme,
      ideal_sheaf_order (S.base_change_along_field_ext L f).ideal x ≤ ((S.base_change_along_field_ext L f).mult : ℕ∞))
    (aeval_cone_gen_resultant : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).dim ≤ T.dim)
    (hP : P (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).dim)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).good_hypotheses)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ derivation_structure_standard_etale_charts ∈ (s.boundary s.length).take keep,
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩ (derivation_structure_standard_etale_charts.support : Set ↥(s.obj s.length)) = ∅)
    (dim_formula : (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
      (comap_ideal_data_list S L f s t D extra) keep).dim ≤ T'.dim)
    (hP' : P (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
      (comap_ideal_data_list S L f s t D extra) keep).dim)
    (h_extend_scheme_2 : (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
      (comap_ideal_data_list S L f s t D extra) keep).good_hypotheses)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (comap_ideal_data_list S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (h_separation_bound : ∀ derivation_structure_standard_etale_charts ∈ (t.boundary t.length).take keep,
      ideal_sheaf_vanishing_set (t.ideal t.length) (S.base_change_along_field_ext L f).mult ∩
        (derivation_structure_standard_etale_charts.support : Set ↥(t.obj t.length)) = ∅)
    (h_decomp_component : ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).good_hypotheses)
    (hPb : P ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).dim)
    (h_witness_79 : ∀ x : ↥((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).scheme,
      ideal_sheaf_order ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).ideal x ≤
        ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).mult : ℕ∞))
    (h_param_power_bound : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).stratum_inclusion,
      ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).finite_type_multiplicity_condition hft) :
    Nonempty (morphism_of_tower_data (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      (divisor_cover_construction.conditional_resolution_step hinv T' (fun S' _ i => A i S') (S.base_change_along_field_ext L f) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion)
        keep j).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => A i S') S s extra keep
        j).to_ideal_sheaf_data.toblowup_sequence) := by
  classical
  have hlen : t.length = s.length := equal_length_under_compatible_morphism S L f s t D
  have hm' : 1 ≤ (S.base_change_along_field_ext L f).mult := hm
  have hbe : comap_ideal_data_list S L f s t D extra = extra.map (fun A => A.comap D.top_stratum_inclusion) := rfl
  obtain ⟨lift_result, heq1, -⟩ :=
    stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P A positive_dot_set j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) S hV hm hO s extra keep locally_finite_type_9 hdim hP hVc hj hsep
  obtain ⟨h_eq2, heq2, -⟩ :=
    stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T' P A positive_dot_set j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) (S.base_change_along_field_ext L f) hV' hm' h_comap_bound t (comap_ideal_data_list S L f s t D extra) keep
      h_locally_finite_type_8 dim_formula hP' h_extend_scheme_2 hj' h_separation_bound
  have hcz : CharZero S.base := hV.charZero
  have smooth_instance_3 : AlgebraicGeometry.Smooth
      ((s.proj s.length ≫ S.stratum_inclusion : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    hVc.smooth
  have h_smooth_18 : AlgebraicGeometry.Smooth
      ((t.proj t.length ≫ (S.base_change_along_field_ext L f).stratum_inclusion :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    h_extend_scheme_2.smooth
  have locally_finite_type_5 : AlgebraicGeometry.LocallyOfFiniteType
      ((s.proj s.length ≫ S.stratum_inclusion : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    locally_finite_type_9
  have h_locally_finite_type_6 : AlgebraicGeometry.LocallyOfFiniteType
      ((t.proj t.length ≫ (S.base_change_along_field_ext L f).stratum_inclusion :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    h_locally_finite_type_8
  have hbase : IsPullback (D.comp t.length le_rfl)
      (t.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion t.length)
      (s.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion t.length)
      (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f)) :=
    tower_limit_pullback
      (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))
      t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence t.length D.comp D.comp_zero D.pullback
      t.length le_rfl
  have pullback_eq_2 := is_pullback_eq_index_cast s.to_ideal_sheaf_data.toblowup_sequence hlen hbase
  have h_paste_vert := pullback_eq_2.paste_vert
    (IsPullback.of_hasPullback S.stratum_inclusion (spec_map_of_field_hom S.base L f))
  have e1 : t.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion t.length = t.proj t.length :=
    deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_proj_eq t t.length
  have e2 : s.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion s.length = s.proj s.length :=
    deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_proj_eq s s.length
  have hsq : IsPullback D.top_stratum_inclusion (t.proj t.length ≫ (S.base_change_along_field_ext L f).stratum_inclusion)
      (s.proj s.length ≫ S.stratum_inclusion) (spec_map_of_field_hom S.base L f) := by
    rw [← e1, ← e2]
    exact h_paste_vert
  have term_ymtnqt : IsPullback D.top_stratum_inclusion (t.proj t.length ≫ (S.base_change_along_field_ext L f).stratum_inclusion)
      (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion
      (spec_map_of_field_hom (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base L f) := hsq
  obtain ⟨ι, hfst, hsnd⟩ :
      ∃ e : t.obj t.length ≅ pullback (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion
          (spec_map_of_field_hom (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base L f),
        (e.hom ≫ pullback.fst (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion
            (spec_map_of_field_hom (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base L f) = D.top_stratum_inclusion) ∧
          (e.hom ≫ pullback.snd (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion
              (spec_map_of_field_hom (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base L f)
            = t.proj t.length ≫ (S.base_change_along_field_ext L f).stratum_inclusion) :=
    ⟨term_ymtnqt.isoPullback, term_ymtnqt.isoPullback_hom_fst, term_ymtnqt.isoPullback_hom_snd⟩
  have is_iso_hom : IsIso ι.hom := inferInstance
  have h_smooth_instance : AlgebraicGeometry.Smooth ι.hom := inferInstance
  have iota_surjective : AlgebraicGeometry.Surjective ι.hom := inferInstance
  have log_height_division_bound := (deformation_data_ideal_sheaf_smooth_resolution.chain_satisfies_tower_condition s).exists_mth_root_in_idele_group
  have hpi := deformation_data_ideal_sheaf_smooth_resolution.ideal_eq_comap (d := s.toscheme_tower) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f)) t D log_height_division_bound
    t.length le_rfl
  have hpb := deformation_data_ideal_sheaf_smooth_resolution.boundary_eq_map_comap (d := s.toscheme_tower) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f)) t D h_family_bound aeval_cone_gen_resultant
    t.length le_rfl
  have pm_intertwining_2 : deformation_data_ideal_sheaf_smooth_resolution.pullback_map_x (q := (S.base_change_along_field_ext L f).stratum_inclusion)
      (g := pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f)) (I := S.ideal) (m := S.mult)
      (E := S.boundary) (d := s.toscheme_tower) t D t.length le_rfl ≫
        eqToHom (congrArg (fun n => s.obj n) hlen) = D.top_stratum_inclusion := rfl
  have ideal_comap_eq : t.ideal t.length = (s.ideal s.length).comap D.top_stratum_inclusion := by
    refine hpi.trans ?_
    rw [deformation_data_ideal_sheaf_smooth_resolution.chain_ideal_extraction s t.length (le_of_eq hlen),
      deformation_data_ideal_sheaf_smooth_resolution.ideal_eq_of_index_eq s hlen, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => (s.ideal s.length).comap q) pm_intertwining_2
  have boundary_prop_5 : t.boundary t.length
      = (s.boundary s.length).map (fun A => A.comap D.top_stratum_inclusion) := by
    refine hpb.trans ?_
    rw [deformation_data_ideal_sheaf_smooth_resolution.chain_boundary_extraction s t.length (le_of_eq hlen),
      deformation_data_ideal_sheaf_smooth_resolution.boundary_eq_of_index_eq s hlen, List.map_map]
    refine List.map_congr_left fun A _ => ?_
    simp only [Function.comp_apply, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => A.comap q) pm_intertwining_2
  have terminal_lift_top := derivative_comap_from_hypothesis hderiv S.base L f
    (s.proj s.length ≫ S.stratum_inclusion) (t.proj t.length ≫ (S.base_change_along_field_ext L f).stratum_inclusion)
    D.top_stratum_inclusion hsq (s.ideal s.length) S.mult
  have fiber_product_construction : (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
        (comap_ideal_data_list S L f s t D extra) keep).ideal
      = ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).ideal.comap ι.hom := by
    have hA : ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).ideal.comap ι.hom
        = (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s locally_finite_type_9).comap D.top_stratum_inclusion := by
      refine Eq.trans (congrArg (fun I => I.comap ι.hom)
        (torsion_data.base_change_ideal_eq (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep) L f)) ?_
      refine Eq.trans (Scheme.IdealSheafData.comap_comp _ _ _).symm ?_
      refine Eq.trans (congrArg
        (fun m => (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).ideal.comap m) hfst) ?_
      exact congrArg (fun I => I.comap D.top_stratum_inclusion)
        (stratification_lift_construction.blowup_ideal_eq_target S s locally_finite_type_9 extra keep)
    have hB : (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
          (comap_ideal_data_list S L f s t D extra) keep).ideal
        = (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s locally_finite_type_9).comap D.top_stratum_inclusion := by
      rw [stratification_lift_construction.blowup_ideal_eq_target (S.base_change_along_field_ext L f) t h_locally_finite_type_8 (comap_ideal_data_list S L f s t D extra) keep,
        stratification_lift_construction.terminal_ideal_sheaf_data_unfold (S.base_change_along_field_ext L f) t h_locally_finite_type_8, stratification_lift_construction.terminal_ideal_sheaf_data_unfold S s locally_finite_type_9,
        ideal_comap_eq]
      exact terminal_lift_top
    exact hB.trans hA.symm
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
        (comap_ideal_data_list S L f s t D extra) keep).boundary
      = (((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).boundary).map
          (fun derivation_structure_standard_etale_charts => derivation_structure_standard_etale_charts.comap ι.hom) := by
    have r1 : (((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).boundary).map
          (fun derivation_structure_standard_etale_charts => derivation_structure_standard_etale_charts.comap ι.hom)
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.top_stratum_inclusion) := by
      refine Eq.trans (congrArg (fun l => l.map (fun derivation_structure_standard_etale_charts => derivation_structure_standard_etale_charts.comap ι.hom))
        (torsion_data.base_change_boundary_eq
          (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep) L f)) ?_
      refine Eq.trans (comap_map_composition_ideal_sheaf_smooth_resolution ι.hom
        (pullback.fst (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion
          (spec_map_of_field_hom (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base L f))
        (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).boundary) ?_
      refine Eq.trans (congrArg (fun m =>
        (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).boundary.map
          (fun A => A.comap m)) hfst) ?_
      exact congrArg (fun l => l.map (fun A => A.comap D.top_stratum_inclusion))
        (atlas_tower_lift_construction.extend_scheme_boundary_eq S s locally_finite_type_9 extra keep)
    have r2 : (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
          (comap_ideal_data_list S L f s t D extra) keep).boundary
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.top_stratum_inclusion) := by
      refine Eq.trans (atlas_tower_lift_construction.extend_scheme_boundary_eq (S.base_change_along_field_ext L f) t h_locally_finite_type_8
        (comap_ideal_data_list S L f s t D extra) keep) ?_
      exact comap_distributes_over_append_drop D.top_stratum_inclusion extra (s.boundary s.length)
        (comap_ideal_data_list S L f s t D extra) (t.boundary t.length) keep hbe boundary_prop_5
    exact r2.trans r1.symm
  have h_pullback_struct : ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).pullback_structure
        (t.obj t.length)
        (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
          (comap_ideal_data_list S L f s t D extra) keep).stratum_inclusion ι.hom
      = atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8 (comap_ideal_data_list S L f s t D extra) keep :=
    state_congruence _ fiber_product_construction.symm rfl homogeneous_poly_eval_bound_galois_valuation_analytic_structure.symm
  have h_locally_finite_type_22 : AlgebraicGeometry.LocallyOfFiniteType
      (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion := hVc.locally_finite_type_13
  have h_comap_over : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).multiplicity_bound_torsion_data_pullback_tower :=
    stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum S hV hm hO s locally_finite_type_9 extra keep hVc
  have hD1 : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).finite_type_multiplicity_condition h_locally_finite_type_22 :=
    stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum S hV hm hO s locally_finite_type_9 extra keep hVc
  have hj1 : j < (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).boundary.length :=
    lt_of_lt_of_eq hj (congrArg List.length
      (atlas_tower_lift_construction.extend_scheme_boundary_eq S s locally_finite_type_9 extra keep)).symm
  have h_mult_bound_4 : ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).multiplicity_bound_torsion_data_pullback_tower :=
    (torsion_data.multiplicity_bound_iff _).mpr h_witness_79
  have boundary_length_x : ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).boundary.length
      = (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).boundary.length :=
    (congrArg List.length
      (torsion_data.base_change_boundary_eq (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep) L f)).trans
      (List.length_map _)
  have h_intermediate :
      j < ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f).boundary.length :=
    lt_of_lt_of_eq hj1 boundary_length_x.symm
  have hbc := hspec.base_change_tower_strong_inclusion (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep)
    hVc hP h_comap_over hD1 hj1 L f h_decomp_component hPb h_mult_bound_4 (h_param_power_bound h_decomp_component.locally_finite_type_13) h_intermediate
  have h_extra_hypothesis : (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
      (comap_ideal_data_list S L f s t D extra) keep).multiplicity_bound_torsion_data_pullback_tower :=
    stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum (S.base_change_along_field_ext L f) hV' hm' h_comap_bound t h_locally_finite_type_8
      (comap_ideal_data_list S L f s t D extra) keep h_extend_scheme_2
  have h_extend_scheme_6 : (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
      (comap_ideal_data_list S L f s t D extra) keep).finite_type_multiplicity_condition h_extend_scheme_2.locally_finite_type_13 :=
    stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum (S.base_change_along_field_ext L f) hV' hm' h_comap_bound t h_locally_finite_type_8
      (comap_ideal_data_list S L f s t D extra) keep h_extend_scheme_2
  have hj2 : j < (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
      (comap_ideal_data_list S L f s t D extra) keep).boundary.length :=
    lt_of_lt_of_eq hj' (congrArg List.length
      (atlas_tower_lift_construction.extend_scheme_boundary_eq (S.base_change_along_field_ext L f) t h_locally_finite_type_8
        (comap_ideal_data_list S L f s t D extra) keep)).symm
  have tower_induction := @boundary_step_inductive_hypothesis.tower_induction_smooth_surjective P j (A j) positive_dot_set hspec
    ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f) h_decomp_component hPb h_mult_bound_4
    (h_param_power_bound h_decomp_component.locally_finite_type_13) h_intermediate (t.obj t.length)
    (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
      (comap_ideal_data_list S L f s t D extra) keep).stratum_inclusion
    ι.hom h_smooth_instance iota_surjective hsnd
    (tower_field_transport h_pullback_struct h_extend_scheme_2) (tower_dim_transport P h_pullback_struct hP')
    (tower_property_transport h_pullback_struct h_extra_hypothesis)
    (tower_locally_finite_type_transport h_pullback_struct _ _ h_extend_scheme_6)
    (tower_boundary_length_transport h_pullback_struct hj2)
  have h_smooth_28 : morphism_respects_complexes ι.hom
      (A j (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
        (comap_ideal_data_list S L f s t D extra) keep)).toblowup_sequence
      (A j ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).base_change_along_field_ext L f)).toblowup_sequence :=
    tower_compatible_morphism_transport (A j) h_pullback_struct (HEq.refl ι.hom) tower_induction
  have hcomp := compatible_morphism_eq_subst hfst (h_smooth_28.comp hbc)
  have disc_ne_zero := (hcomp.tower_morphism_iso_source (scheme_tower.chain_membership_witness _).symm).tower_morphism_iso_target
    (scheme_tower.chain_membership_witness _).symm
  have fourier_parity := scheme_tower.tow_eq_target
    (scheme_tower.to_diagram (A j (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep)).toblowup_sequence)
    (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult (s.boundary s.length) lift_result
  have implies_euclidean_plane := scheme_tower.tow_eq_target
    (scheme_tower.to_diagram (A j (atlas_tower_lift_construction.extend_scheme_def (S.base_change_along_field_ext L f) t h_locally_finite_type_8
      (comap_ideal_data_list S L f s t D extra) keep)).toblowup_sequence)
    (t.proj t.length ≫ (S.base_change_along_field_ext L f).stratum_inclusion) (t.ideal t.length) (S.base_change_along_field_ext L f).mult
    (t.boundary t.length) h_eq2
  have local_cont_diff_congruence_2 := tower_compatible_eq_subst implies_euclidean_plane.symm fourier_parity.symm disc_ne_zero.of_exists_comp
  have main := tower_compatible_eq_subst_morphism heq1.symm heq2.symm
    (deformation_data_ideal_sheaf_smooth_resolution.compatibility_of_compatible_pairs_under_morphism
      (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f)) s _ t _ hinv D local_cont_diff_congruence_2)
  exact ⟨main.of_exists_comp⟩

end stratification_lift_construction

end ideal_sheaf_smooth_resolution

end
