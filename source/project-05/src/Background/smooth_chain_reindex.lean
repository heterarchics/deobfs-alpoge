import Mathlib
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.scheme_tower_limits
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_multiplicity
import Background.closed_immersion_pullback
import Background.scheme_cover_splicing
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_restriction_3
import Background.ideal_sheaf_pullback_tower
import Background.divisor_cover_construction
import Background.ideal_sheaf_deriv_bound
import Background.resolution_singularity_inductive
import Background.tower_morphism_descent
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

namespace morphism_of_tower_data

theorem smooth_of_smooth_chain_comp {X' X : Scheme.{u}} {g : X' ⟶ X} [AlgebraicGeometry.Smooth g]
    {t : blowup_sequence X'} {s : blowup_sequence X} (D : morphism_of_tower_data g t s)
    (i : ℕ) (hi : i ≤ t.length) : AlgebraicGeometry.Smooth (D.comp i hi) := by
  have hsq : IsPullback (D.comp i hi) (t.stratum_inclusion i) (s.stratum_inclusion i) g :=
    tower_limit_pullback g t s t.length D.comp D.comp_zero
      D.pullback i hi
  have hbc : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) := inferInstance
  exact hbc.of_isPullback hsq.flip ‹AlgebraicGeometry.Smooth g›

end morphism_of_tower_data

namespace deformation_data_ideal_sheaf_smooth_resolution

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem proj_eq_of_index_eq_tower_step_data_construction_3 (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) {i j : ℕ} (h : i = j) :
    u.proj i = eqToHom (congrArg (fun n => u.obj n) h) ≫ u.proj j := by
  subst h
  simp

theorem ideal_eq_of_index_eq (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) {i j : ℕ} (h : i = j) :
    u.ideal i = (u.ideal j).comap (eqToHom (congrArg (fun n => u.obj n) h)) := by
  subst h
  simp

theorem boundary_eq_of_index_eq (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) {i j : ℕ} (h : i = j) :
    u.boundary i =
      (u.boundary j).map (fun A => A.comap (eqToHom (congrArg (fun n => u.obj n) h))) := by
  subst h
  simp

end deformation_data_ideal_sheaf_smooth_resolution

theorem morphism_respects_complexes.approx_eq_gamma {X' X : Scheme.{u}} {φ : X' ⟶ X} {B₁ B₂ : blowup_sequence X'}
    {C₁ C₂ : blowup_sequence X} (h₁ : B₁ = B₂) (h₂ : C₁ = C₂)
    (hh : morphism_respects_complexes φ B₁ C₁) : morphism_respects_complexes φ B₂ C₂ := by
  subst h₁
  subst h₂
  exact hh

theorem morphism_of_tower_data.nonempty_relation_respects_equality {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : blowup_sequence X'} {s s' : blowup_sequence X} (h₁ : t = t') (h₂ : s = s')
    (h : Nonempty (morphism_of_tower_data g t s)) : Nonempty (morphism_of_tower_data g t' s') := by
  subst h₁
  subst h₂
  exact h

namespace stratification_lift_construction

@[reducible] noncomputable def reindex_morphism (S : torsion_data.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ S.scheme) : torsion_data.{u} :=
  S.pullback_structure Y (g ≫ S.stratum_inclusion) g

variable (S : torsion_data.{u}) {Y : Scheme.{u}} (g : Y ⟶ S.scheme)
  (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
  (t : deformation_data_ideal_sheaf_smooth_resolution (reindex_morphism S g).stratum_inclusion (reindex_morphism S g).ideal (reindex_morphism S g).mult
      (reindex_morphism S g).boundary)
  (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)

include D in
theorem chain_lengths_equal : t.length = s.length :=
  D.length_eq

noncomputable def chain_terminal_morphism : t.obj t.length ⟶ s.obj s.length :=
  D.top_stratum_inclusion

theorem lift_eq_underlying_morphism : chain_terminal_morphism S g s t D = D.top_stratum_inclusion := rfl

@[reducible] noncomputable def map_ideal_sheaf_data_comap (L : List (s.obj s.length).IdealSheafData) :
    List (t.obj t.length).IdealSheafData :=
  L.map (fun A => A.comap (chain_terminal_morphism S g s t D))

private theorem eqToHom_compose_transition {X : Scheme.{u}} (s : blowup_sequence X) {a b : ℕ}
    (h : a = b) :
    eqToHom (congrArg (fun n => s.blowup_sequence_term n) h) ≫ s.stratum_inclusion b = s.stratum_inclusion a := by
  subst h
  simp

private theorem comm_square_top_morphism {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : blowup_sequence X'} {s : blowup_sequence X} (D : morphism_of_tower_data g t s) :
    D.top_stratum_inclusion ≫ s.stratum_inclusion s.length = t.stratum_inclusion t.length ≫ g := by
  have key := tower_limit_pullback g t s t.length D.comp D.comp_zero
    D.pullback t.length le_rfl
  rw [morphism_of_tower_data.terminal_morphism_unfold, Category.assoc, eqToHom_compose_transition s D.length_eq]
  exact key.w

theorem lift_commutes_with_projection_to_S :
    chain_terminal_morphism S g s t D ≫ (s.proj s.length ≫ S.stratum_inclusion) =
      t.proj t.length ≫ (g ≫ S.stratum_inclusion) := by
  have h2 : chain_terminal_morphism S g s t D ≫ s.proj s.length = t.proj t.length ≫ g := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.deformation_data_proj_eq_underlying_proj s s.length,
      deformation_data_ideal_sheaf_smooth_resolution.deformation_data_proj_eq_underlying_proj t t.length]
    exact comm_square_top_morphism D
  have h3 : (chain_terminal_morphism S g s t D ≫ s.proj s.length) ≫ S.stratum_inclusion
      = (t.proj t.length ≫ g) ≫ S.stratum_inclusion :=
    congrArg (fun φ : t.obj t.length ⟶ S.scheme => φ ≫ S.stratum_inclusion) h2
  exact (Category.assoc _ _ _).symm.trans (h3.trans (Category.assoc _ _ _))

theorem lift_commutes_with_projection_to_S_alt :
    chain_terminal_morphism S g s t D ≫ (s.proj s.length ≫ S.stratum_inclusion) =
      t.proj t.length ≫ (reindex_morphism S g).stratum_inclusion := by
  have h : g ≫ S.stratum_inclusion = (reindex_morphism S g).stratum_inclusion :=
    (torsion_data.pullback_map_to_spec S Y (g ≫ S.stratum_inclusion) g).symm
  refine (lift_commutes_with_projection_to_S S g s t D).trans ?_
  exact congrArg (fun f => t.proj t.length ≫ f) h

private theorem comap_eqToHom_index_eq
    (F : ℕ → Scheme.{u}) (J : ∀ n : ℕ, (F n).IdealSheafData) {a b : ℕ} (hab : a = b)
    {Z : Scheme.{u}} (f : Z ⟶ F a) :
    (J a).comap f = (J b).comap (f ≫ eqToHom (congrArg F hab)) := by
  subst hab
  simp

theorem ideal_top_eq_comap :
    t.ideal t.length = (s.ideal s.length).comap (chain_terminal_morphism S g s t D) := by
  have hL : t.length = s.length := D.length_eq
  have key := deformation_data_ideal_sheaf_smooth_resolution.ideal_eq_comap (I := S.ideal) (m := S.mult) (E := S.boundary)
    (d := s.toscheme_tower) t D s.tower_satisfies_condition_tower_step_data_construction.exists_mth_root_in_idele_group t.length le_rfl
  refine key.trans ?_
  rw [s.tower_ideal_eq_ideal t.length hL.le]
  exact comap_eqToHom_index_eq s.obj s.ideal hL _

private theorem boundary_index_eq_comap {ceil_t_pow : Type u} [Field ceil_t_pow] {shifted_basis_2 shifted_basis_vector : Scheme.{u}}
    {qq : shifted_basis_2 ⟶ Spec (CommRingCat.of ceil_t_pow)} {gg : shifted_basis_2 ⟶ shifted_basis_vector} [AlgebraicGeometry.Flat gg]
    {II : shifted_basis_vector.IdealSheafData} {mm : ℕ} {embed_lower_right : List shifted_basis_vector.IdealSheafData} {generator_difference_2 : scheme_tower shifted_basis_vector}
    (tt : deformation_data_ideal_sheaf_smooth_resolution qq (II.comap gg) mm (embed_lower_right.map fun A => A.comap gg))
    (prod_linear_derivation_polynomial : morphism_of_tower_data gg tt.to_ideal_sheaf_data.toblowup_sequence generator_difference_2.to_sphereLike)
    (h_det_nonzero : ∀ i ≤ generator_difference_2.length, AlgebraicGeometry.IsLocallyNoetherian (generator_difference_2.obj i))
    (aeval_cone_gen_resultant : ∀ i ≤ tt.length, AlgebraicGeometry.IsLocallyNoetherian (tt.obj i))
    (i j : ℕ) (hi : i ≤ tt.length) (hij : i = j) :
    tt.boundary i =
      (generator_difference_2.iterated_boundary_list embed_lower_right j).map
        (fun A => A.comap (tt.pullback_map_x prod_linear_derivation_polynomial i hi ≫ eqToHom (congrArg (fun n => generator_difference_2.obj n) hij))) := by
  subst hij
  simp only [eqToHom_refl, Category.comp_id]
  exact tt.boundary_eq_map_comap prod_linear_derivation_polynomial h_det_nonzero aeval_cone_gen_resultant i hi

theorem boundary_top_eq_comap [AlgebraicGeometry.Flat g]
    (h_family_bound : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (aeval_cone_gen_resultant : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i)) :
    t.boundary t.length =
      (s.boundary s.length).map (fun A => A.comap (chain_terminal_morphism S g s t D)) := by
  have hlen : t.length = s.length := D.length_eq
  have key := boundary_index_eq_comap (generator_difference_2 := s.toscheme_tower) (II := S.ideal) (mm := S.mult)
    (embed_lower_right := S.boundary) (gg := g) t D h_family_bound aeval_cone_gen_resultant t.length s.length le_rfl hlen
  rw [deformation_data_ideal_sheaf_smooth_resolution.tower_boundary_eq_pullback s s.length le_rfl] at key
  exact key

private theorem smooth_eqToHom {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (h : Y = Y')
    (hf : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.Smooth (f ≫ eqToHom h) := by
  subst h
  simp only [eqToHom_refl, Category.comp_id]
  exact hf

private theorem smooth_terminal_map {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth g] {t : blowup_sequence X'} {s : blowup_sequence X}
    (D : morphism_of_tower_data g t s) : AlgebraicGeometry.Smooth D.top_stratum_inclusion := by
  rw [morphism_of_tower_data.terminal_morphism_unfold]
  exact smooth_eqToHom _ _ (morphism_of_tower_data.smooth_of_smooth_chain_comp D t.length le_rfl)

theorem lift_smooth [AlgebraicGeometry.Smooth g] :
    AlgebraicGeometry.Smooth (chain_terminal_morphism S g s t D) := by
  rw [lift_eq_underlying_morphism]
  exact smooth_terminal_map D

private theorem surjective_eqToHom {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (hf : AlgebraicGeometry.Surjective f) (h : Y = Z) :
    AlgebraicGeometry.Surjective (f ≫ eqToHom h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact hf

private theorem lift_morphism_surjective {X' X : Scheme.{u}} {g : X' ⟶ X}
    [AlgebraicGeometry.Surjective g] {t : blowup_sequence X'} {s : blowup_sequence X}
    (D : morphism_of_tower_data g t s) : AlgebraicGeometry.Surjective D.top_stratum_inclusion := by
  rw [morphism_of_tower_data.terminal_morphism_unfold]
  exact surjective_eqToHom _
    (tower_morphism_surjective g t s t.length D.comp D.comp_zero D.pullback
      t.length le_rfl) _

theorem lift_surjective_stratification_lift_construction [AlgebraicGeometry.Surjective g] :
    AlgebraicGeometry.Surjective (chain_terminal_morphism S g s t D) := by
  rw [lift_eq_underlying_morphism]
  exact lift_morphism_surjective D

private theorem iterated_ideal_eq_of_eq (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} {p q : X ⟶ Spec (CommRingCat.of k)} (hpq : p = q)
    (hp : AlgebraicGeometry.LocallyOfFiniteType p)
    (hq : AlgebraicGeometry.LocallyOfFiniteType q)
    {I J : X.IdealSheafData} (hIJ : I = J) {m n : ℕ} (hmn : m = n) :
    @optimal_ideal_sheaf k _ _ X p hp I m = @optimal_ideal_sheaf k _ _ X q hq J n := by
  subst hpq
  subst hIJ
  subst hmn
  rfl

theorem comap_commutes_with_base_change [AlgebraicGeometry.Smooth g]
    (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (reindex_morphism S g).stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).good_hypotheses) :
    (terminal_ideal_sheaf_data_stratification_lift_construction S s locally_finite_type_9).comap (chain_terminal_morphism S g s t D) = terminal_ideal_sheaf_data_stratification_lift_construction (reindex_morphism S g) t h_locally_finite_type_8 := by
  have centralizer_adjoin_approx : chain_terminal_morphism S g s t D ≫ (s.proj s.length ≫ S.stratum_inclusion)
      = t.proj t.length ≫ (reindex_morphism S g).stratum_inclusion := lift_commutes_with_projection_to_S_alt S g s t D
  have fiber_product_construction : t.ideal t.length = (s.ideal s.length).comap (chain_terminal_morphism S g s t D) :=
    ideal_top_eq_comap S g s t D
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion) := by
    have h0 := hVc.smooth
    rwa [thickening_data_base_scheme S s locally_finite_type_9 extra keep] at h0
  have := locally_finite_type_9
  have := h_locally_finite_type_8
  have := lift_smooth S g s t D
  have : AlgebraicGeometry.LocallyOfFiniteType
      (chain_terminal_morphism S g s t D ≫ (s.proj s.length ≫ S.stratum_inclusion)) := by
    rw [centralizer_adjoin_approx]
    exact h_locally_finite_type_8
  rw [terminal_ideal_sheaf_data_unfold, terminal_ideal_sheaf_data_unfold,
    ← multiplicity_comap_smooth_ideal_sheaf_smooth_resolution S.base (s.proj s.length ≫ S.stratum_inclusion) (chain_terminal_morphism S g s t D)
      (s.ideal s.length) S.mult]
  exact iterated_ideal_eq_of_eq S.base centralizer_adjoin_approx _ _ fiber_product_construction.symm
    (torsion_data.pullback_multiplicity S Y (g ≫ S.stratum_inclusion) g).symm

theorem boundary_preserved_under_base_change [AlgebraicGeometry.Smooth g]
    (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (reindex_morphism S g).stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).good_hypotheses) :
    ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).pullback_structure (t.obj t.length)
          (chain_terminal_morphism S g s t D ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
          (chain_terminal_morphism S g s t D)).set_boundary
        (@List.append (t.obj t.length).IdealSheafData (map_ideal_sheaf_data_comap S g s t D extra)
          ((t.boundary t.length).drop keep)) =
      atlas_tower_lift_construction.extend_scheme_def (reindex_morphism S g) t h_locally_finite_type_8 (map_ideal_sheaf_data_comap S g s t D extra) keep := by
  have forall_index_leq : chain_terminal_morphism S g s t D ≫ (s.proj s.length ≫ S.stratum_inclusion)
      = t.proj t.length ≫ (reindex_morphism S g).stratum_inclusion := lift_commutes_with_projection_to_S_alt S g s t D
  have h_ideal_vanishes : (terminal_ideal_sheaf_data_stratification_lift_construction S s locally_finite_type_9).comap (chain_terminal_morphism S g s t D) = terminal_ideal_sheaf_data_stratification_lift_construction (reindex_morphism S g) t h_locally_finite_type_8 :=
    comap_commutes_with_base_change S g s t D locally_finite_type_9 h_locally_finite_type_8 extra keep hVc
  simp only [atlas_tower_lift_construction.extend_scheme_def, torsion_data.pullback_structure, torsion_data.set_boundary]
  congr 1

private theorem map_comap_distributes_over_append_drop {X₁ X₂ : Scheme.{u}} (f : X₁ ⟶ X₂)
    (E bounded_by_m : List X₂.IdealSheafData) (h_ideal_sheaf_list : List X₁.IdealSheafData) (n : ℕ)
    (h : h_ideal_sheaf_list = bounded_by_m.map (fun A' => A'.comap f)) :
    List.map (fun derivation_structure_standard_etale_charts : X₂.IdealSheafData => derivation_structure_standard_etale_charts.comap f) (E ++ bounded_by_m.drop n)
      = List.map (fun derivation_structure_standard_etale_charts : X₂.IdealSheafData => derivation_structure_standard_etale_charts.comap f) E ++ h_ideal_sheaf_list.drop n := by
  subst h
  rw [List.map_append, List.map_drop]

private theorem inductive_step_preserves_property {P : ℕ → Prop} {pair_element : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : boundary_step_inductive_hypothesis P pair_element A B) (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion) (hD : T.finite_type_multiplicity_condition hft)
    (h_j_eq_comp : pair_element < T.boundary.length)
    (local_index_type : Scheme.{u}) (q : local_index_type ⟶ Spec (CommRingCat.of T.base)) (h : local_index_type ⟶ T.scheme)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth h) (transcendence_basis_implies_intermediate_field_generation : AlgebraicGeometry.Surjective h)
    (hq : h ≫ T.stratum_inclusion = q) (E' : List local_index_type.IdealSheafData)
    (hbe : torsion_data.equivalent_non_top (T.pullback_structure local_index_type q h).boundary E')
    (h_intro_86 : List.take (pair_element + 1) E' = List.take (pair_element + 1) (T.pullback_structure local_index_type q h).boundary)
    (hV2 : ((T.pullback_structure local_index_type q h).set_boundary E').good_hypotheses)
    (hP2 : P ((T.pullback_structure local_index_type q h).set_boundary E').dim)
    (h_extra_hypothesis : ((T.pullback_structure local_index_type q h).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
    (h_lft : AlgebraicGeometry.LocallyOfFiniteType
      ((T.pullback_structure local_index_type q h).set_boundary E').stratum_inclusion)
    (local_cont_diff_congruence_2 : ((T.pullback_structure local_index_type q h).set_boundary E').finite_type_multiplicity_condition h_lft)
    (pair_lt_boundary : pair_element < ((T.pullback_structure local_index_type q h).set_boundary E').boundary.length) :
    morphism_respects_complexes h (A ((T.pullback_structure local_index_type q h).set_boundary E')).toblowup_sequence
      (A T).toblowup_sequence := by
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  have := transcendence_basis_implies_intermediate_field_generation
  exact hspec.h_inductive_step_3 T hV hP hO hD h_j_eq_comp local_index_type q h hq E' hbe h_intro_86 hV2 hP2 h_extra_hypothesis local_cont_diff_congruence_2 pair_lt_boundary

theorem main_base_change_nonempty [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g]
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (P : ℕ → Prop) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ)
    (hspec : boundary_step_inductive_hypothesis P j (A j) B)
    (rc : (S' : torsion_data.{u}) → S'.dim ≤ T.dim → ℕ → S'.tower_data_type)
    (hrc : ∀ (S' : torsion_data.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType (t.proj t.length ≫ (reindex_morphism S g).stratum_inclusion))
    (hV : S.good_hypotheses) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (h_family_bound : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (reindex_morphism S g).good_hypotheses)
    (h_comap_bound : ∀ x : ↥(reindex_morphism S g).scheme,
      ideal_sheaf_order (reindex_morphism S g).ideal x ≤ (((reindex_morphism S g).mult : ℕ) : ℕ∞))
    (aeval_cone_gen_resultant : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).dim ≤ T.dim)
    (hP : P (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).dim)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).good_hypotheses)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ derivation_structure_standard_etale_charts ∈ (s.boundary s.length).take keep,
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩ (derivation_structure_standard_etale_charts.support : Set ↥(s.obj s.length)) = ∅)
    (dim_formula : (atlas_tower_lift_construction.extend_scheme_def (reindex_morphism S g) t h_locally_finite_type_8
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion) keep).dim ≤ T.dim)
    (hP' : P (atlas_tower_lift_construction.extend_scheme_def (reindex_morphism S g) t h_locally_finite_type_8
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion) keep).dim)
    (h_extend_scheme_2 : (atlas_tower_lift_construction.extend_scheme_def (reindex_morphism S g) t h_locally_finite_type_8
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion) keep).good_hypotheses)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion)
      ((t.boundary t.length).drop keep)).length)
    (h_separation_bound : ∀ derivation_structure_standard_etale_charts ∈ (t.boundary t.length).take keep,
      ideal_sheaf_vanishing_set (t.ideal t.length) (reindex_morphism S g).mult ∩
        (derivation_structure_standard_etale_charts.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (morphism_of_tower_data g
      (divisor_cover_construction.conditional_resolution_step hinv T rc (reindex_morphism S g) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion)
        keep j).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.conditional_resolution_step hinv T rc S s extra keep j).to_ideal_sheaf_data.toblowup_sequence) := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (chain_terminal_morphism S g s t D) := lift_smooth S g s t D
  have transcendence_basis_implies_intermediate_field_generation : AlgebraicGeometry.Surjective (chain_terminal_morphism S g s t D) := lift_surjective_stratification_lift_construction S g s t D
  have h_nonzero_conductor : (reindex_morphism S g).mult = S.mult :=
    torsion_data.pullback_multiplicity S Y (g ≫ S.stratum_inclusion) g
  have hm' : 1 ≤ (reindex_morphism S g).mult := le_of_le_of_eq hm h_nonzero_conductor.symm
  have hb1 : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).boundary
      = extra ++ (s.boundary s.length).drop keep := rfl
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).pullback_structure (t.obj t.length)
        (chain_terminal_morphism S g s t D ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
        (chain_terminal_morphism S g s t D)).boundary
      = map_ideal_sheaf_data_comap S g s t D extra ++ (t.boundary t.length).drop keep := by
    refine (torsion_data.pullback_boundary (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep)
        (t.obj t.length)
        (chain_terminal_morphism S g s t D ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
        (chain_terminal_morphism S g s t D)).trans ?_
    exact map_comap_distributes_over_append_drop (chain_terminal_morphism S g s t D) extra (s.boundary s.length)
      (t.boundary t.length) keep (boundary_top_eq_comap S g s t D h_family_bound aeval_cone_gen_resultant)
  have hbe : torsion_data.equivalent_non_top
      ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).pullback_structure (t.obj t.length)
        (chain_terminal_morphism S g s t D ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
        (chain_terminal_morphism S g s t D)).boundary
      (map_ideal_sheaf_data_comap S g s t D extra ++ (t.boundary t.length).drop keep) := by
    have hrefl : ∀ L L' : List (t.obj t.length).IdealSheafData,
        L = L' → torsion_data.equivalent_non_top L L' := by
      rintro L L' rfl
      exact torsion_data.equivalent_non_top.Le_refl L
    exact hrefl _ _ homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  have h_intro_86 : List.take (j + 1) (map_ideal_sheaf_data_comap S g s t D extra ++ (t.boundary t.length).drop keep)
      = List.take (j + 1)
          (((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).pullback_structure (t.obj t.length)
            (chain_terminal_morphism S g s t D ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
            (chain_terminal_morphism S g s t D)).boundary) :=
    congrArg (fun l => List.take (j + 1) l) homogeneous_poly_eval_bound_galois_valuation_analytic_structure.symm
  have v_le_bound_expr : ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).pullback_structure (t.obj t.length)
        (chain_terminal_morphism S g s t D ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
        (chain_terminal_morphism S g s t D)).set_boundary
        (map_ideal_sheaf_data_comap S g s t D extra ++ (t.boundary t.length).drop keep)
      = atlas_tower_lift_construction.extend_scheme_def (reindex_morphism S g) t h_locally_finite_type_8
          (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion) keep :=
    boundary_preserved_under_base_change S g s t D locally_finite_type_9 h_locally_finite_type_8 extra keep hVc
  have h_comap_over : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).multiplicity_bound_torsion_data_pullback_tower :=
    blowup_result_has_property h_nonzero_points_sum S hV hm hO s locally_finite_type_9 extra keep hVc
  have hD1 := blowup_result_satisfies_condition h_nonzero_points_sum S hV hm hO s locally_finite_type_9 extra keep hVc
  have h_lt_boundary : j < (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).boundary.length := by
    rw [hb1]
    exact hj
  have truncation_cone := blowup_result_has_property h_nonzero_points_sum (reindex_morphism S g) hV' hm' h_comap_bound t h_locally_finite_type_8
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion) keep h_extend_scheme_2
  have blowup_satisfies_cond := blowup_result_satisfies_condition h_nonzero_points_sum (reindex_morphism S g) hV' hm' h_comap_bound t h_locally_finite_type_8
      (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion) keep h_extend_scheme_2
  have second_deriv_bound : ∀ T' : torsion_data.{u},
      T' = atlas_tower_lift_construction.extend_scheme_def (reindex_morphism S g) t h_locally_finite_type_8
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion) keep →
      T'.good_hypotheses ∧ P T'.dim ∧ T'.multiplicity_bound_torsion_data_pullback_tower ∧ j < T'.boundary.length ∧
        ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T'.stratum_inclusion, T'.finite_type_multiplicity_condition hft := by
    rintro T' rfl
    exact ⟨h_extend_scheme_2, hP', truncation_cone, hj', fun _ => blowup_satisfies_cond⟩
  obtain ⟨hV2, hP2, h_extra_hypothesis, pair_lt_boundary, local_cont_diff_congruence_2⟩ := second_deriv_bound _ v_le_bound_expr
  have h0 := inductive_step_preserves_property hspec (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep)
      hVc hP h_comap_over _ hD1 h_lt_boundary (t.obj t.length)
      (chain_terminal_morphism S g s t D ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
      (chain_terminal_morphism S g s t D) aeval_homogeneous_scaling_span_integrality_transcendence transcendence_basis_implies_intermediate_field_generation rfl
      (map_ideal_sheaf_data_comap S g s t D extra ++ (t.boundary t.length).drop keep) hbe h_intro_86
      hV2 hP2 h_extra_hypothesis hV2.locally_finite_type_13 (local_cont_diff_congruence_2 hV2.locally_finite_type_13) pair_lt_boundary
  have h_morphism_respects_3 : morphism_respects_complexes (chain_terminal_morphism S g s t D)
      (A j (atlas_tower_lift_construction.extend_scheme_def (reindex_morphism S g) t h_locally_finite_type_8
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion) keep)).toblowup_sequence
      (A j (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep)).toblowup_sequence :=
    morphism_respects_complexes.approx_eq_gamma (eq_of_heq ((A j).uniform_family_heq v_le_bound_expr)) rfl h0
  obtain ⟨h_step_2, h_set_eq, -⟩ := recursive_step_with_extension h_nonzero_points_sum hinv T P A B j hspec rc hrc S hV hm hO s
    extra keep locally_finite_type_9 hdim hP hVc hj hsep
  obtain ⟨h_recursive_extension, h_t_filter_eq, -⟩ := recursive_step_with_extension h_nonzero_points_sum hinv T P A B j hspec rc hrc (reindex_morphism S g)
    hV' hm' h_comap_bound t (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.top_stratum_inclusion) keep
    h_locally_finite_type_8 dim_formula hP' h_extend_scheme_2 hj' h_separation_bound
  rw [h_set_eq, h_t_filter_eq]
  refine ⟨(deformation_data_ideal_sheaf_smooth_resolution.composite_tower_morphism_field g s _ t _ hinv D ?_).of_exists_comp⟩
  exact (morphism_respects_complexes.approx_eq_gamma
    (scheme_tower.tow_eq_target _ _ _ _ _ h_recursive_extension).symm
    (scheme_tower.tow_eq_target _ _ _ _ _ h_step_2).symm
    ((h_morphism_respects_3.tower_morphism_iso_source (scheme_tower.chain_membership_witness _).symm).tower_morphism_iso_target
      (scheme_tower.chain_membership_witness _).symm)).of_exists_comp

end stratification_lift_construction

end ideal_sheaf_smooth_resolution

end
