import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.filtration_center_data
import Background.scheme_tower_limits
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.list_take_sheaf_equiv
import Background.base_change_boundary
import Background.boundary_step_multiplicity
import Background.resolution_divisor_condition
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.resolution_sheaf_data
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

def fiber_extension_property (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop :=
  ∀ (T : torsion_data.{u}), T.good_hypotheses → T.dim < n →
    ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E' →
      ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses →
      ((T.base_change_along_field_ext K f).set_boundary E').dim < n →
      morphism_respects_complexes (pullback_fst_specialization_map T K f)
        (L ((T.base_change_along_field_ext K f).set_boundary E')).toblowup_sequence (L T).toblowup_sequence

def smooth_surjective_base_change_property (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop :=
  ∀ (T : torsion_data.{u}), T.good_hypotheses → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h],
      h ≫ T.stratum_inclusion = q →
      ∀ (E' : List Y.IdealSheafData),
        torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
        ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
        ((T.pullback_structure Y q h).set_boundary E').dim < n →
        morphism_respects_complexes h
          (L ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence (L T).toblowup_sequence

theorem fiber_extension_from_inductive_hypothesis (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O) : fiber_extension_property n L :=
  hL.inductive_step_4

theorem smooth_base_change_from_inductive_hypothesis (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O) : smooth_surjective_base_change_property n L :=
  hL.h_inductive_step_5

private theorem heq_to_of_eq (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) {A B : torsion_data.{u}} (h : A = B) :
    HEq (L A).toblowup_sequence (L B).toblowup_sequence := by
  cases h; rfl

structure structural_axioms_for_inductive_step : Prop where
  comap_comap :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g)
  fiber_over_field_preserves_proper_ideal :
    ∀ (T : torsion_data.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (pullback_fst_specialization_map T K f) ≠ ⊤
  boundary_modification_smooth_surjective :
    ∀ (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
      (h_j_le_e : j < E'.length)
      (hD : E'.get ⟨j, h_j_le_e⟩ = (T.boundary.get ⟨j, hj⟩).comap (pullback_fst_specialization_map T K f))
      (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
      (I₀' : (T.base_change_along_field_ext K f).scheme.IdealSheafData)
      (w_target : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
      (_hI : I₀' = I₀.comap (pullback_fst_specialization_map T K f))
      (h_covering_10 : torsion_data.equivalent_non_top
        (List.take (E'.length - 1) (w_target.eraseIdx j))
        (List.map (fun D => D.comap (pullback_fst_specialization_map T K f))
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))),
      ∃ (E'' : List ((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).scheme.IdealSheafData)
        (e : (E'.get ⟨j, h_j_le_e⟩).subscheme ⟶ ((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).scheme)
        (_ : AlgebraicGeometry.Smooth e) (_ : AlgebraicGeometry.Surjective e),
        torsion_data.equivalent_non_top ((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).boundary E'' ∧
        e ≫ pullback_fst_specialization_map (substitute_boundary_subscheme T j hj I₀ E₀) K f =
          boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ (T.base_change_along_field_ext K f).scheme (pullback_fst_specialization_map T K f)
            (E'.get ⟨j, h_j_le_e⟩) hD ∧
        e ≫ (((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').stratum_inclusion =
          (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion ∧
        torsion_data.equivalent_non_top
          (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
            (List.take (E'.length - 1) (w_target.eraseIdx j)))
          (List.map (fun D => D.comap e) E'') ∧
        (((T.base_change_along_field_ext K f).subst (E'.get ⟨j, h_j_le_e⟩).subscheme
              ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion)
              (I₀'.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
                (List.take (E'.length - 1) (w_target.eraseIdx j)))).good_hypotheses →
          (((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').good_hypotheses) ∧
        (((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').dim =
          ((T.base_change_along_field_ext K f).subst (E'.get ⟨j, h_j_le_e⟩).subscheme
              ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion)
              (I₀'.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
              (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
                (List.take (E'.length - 1) (w_target.eraseIdx j)))).dim
  h_axiom_3 :
    ∀ (T : torsion_data.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData),
      ideal_comap_identity ((T.base_change_along_field_ext K f).set_boundary E') =
        (ideal_comap_identity T).comap (pullback_fst_specialization_map T K f)
  structural_axiom :
    ∀ (T : torsion_data.{u}) (j : ℕ) (_hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData),
      torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E' →
      List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary →
      j < E'.length →
      torsion_data.equivalent_non_top
        (List.take (E'.length - 1)
          ((boundary_comap_identity ((T.base_change_along_field_ext K f).set_boundary E')).eraseIdx j))
        (List.map (fun D => D.comap (pullback_fst_specialization_map T K f))
          (List.take (T.boundary.length - 1) ((boundary_comap_identity T).eraseIdx j)))
  inductive_step_axiom :
    ∀ (T : torsion_data.{u}), T.good_hypotheses → T.multiplicity_bound_torsion_data_pullback_tower →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData),
        torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E' →
        ∀ (h_j_le_e : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary →
          ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses →
          boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e =
            (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (pullback_fst_specialization_map T K f) →
          restricted_ideal_at_boundary_j ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e =
            (restricted_ideal_at_boundary_j T j hj).comap (pullback_fst_specialization_map T K f)
  inductive_step_axiom_2 :
    ∀ (T : torsion_data.{u}), T.good_hypotheses → T.multiplicity_bound_torsion_data_pullback_tower →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData),
        torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E' →
        ∀ (h_j_le_e : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary →
          ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses →
          boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e =
            (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (pullback_fst_specialization_map T K f) →
          torsion_data.equivalent_non_top
            (List.take (E'.length - 1)
              ((restricted_boundary_at_j ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e).eraseIdx j))
            (List.map (fun D => D.comap (pullback_fst_specialization_map T K f))
              (List.take (T.boundary.length - 1) ((restricted_boundary_at_j T j hj).eraseIdx j)))

private theorem boundary_step_to_preservation (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (h_structural_axioms : structural_axioms_for_inductive_step.{u}) (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hfe : fiber_extension_property n L) (aeval_homogeneous_scaling_span_integrality_transcendence : smooth_surjective_base_change_property n L) (j : ℕ)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n)
    (hj : j < T.boundary.length) (hcs : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
    (dim_formula : ((T.base_change_along_field_ext K f).set_boundary E').dim ≤ n)
    (h_j_le_e : j < E'.length)
    (hcs' : (ideal_sheaf_vanishing_set ((T.base_change_along_field_ext K f).set_boundary E').ideal T.mult).Nonempty)
    (hD : E'.get ⟨j, h_j_le_e⟩ = (T.boundary.get ⟨j, hj⟩).comap (pullback_fst_specialization_map T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (w_target : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (pullback_fst_specialization_map T K f))
    (hE : torsion_data.equivalent_non_top (List.take (E'.length - 1) (w_target.eraseIdx j))
      (List.map (fun D => D.comap (pullback_fst_specialization_map T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (h_intro_100 : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses)
    (h_mem_set_6 : (substitute_boundary_subscheme ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e I₀' w_target).good_hypotheses) :
    morphism_respects_complexes
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ (T.base_change_along_field_ext K f).scheme (pullback_fst_specialization_map T K f)
        (E'.get ⟨j, h_j_le_e⟩) hD)
      (L (substitute_boundary_subscheme ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e I₀' w_target)).toblowup_sequence
      (L (substitute_boundary_subscheme T j hj I₀ E₀)).toblowup_sequence := by
  obtain ⟨E'', e, h_eq_7, h_e_double_prime, ha, hb, hc, h_extra_bound_3, h_intro_97, hfd⟩ :=
    h_structural_axioms.boundary_modification_smooth_surjective T j hj K f E' h_j_le_e hD I₀ E₀ I₀' w_target hI hE
  have h_diag_result : (((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').good_hypotheses := h_intro_97 h_mem_set_6
  have h_det_eq_4 : (((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').dim < n := by
    rw [hfd]
    exact lt_of_lt_of_le
      (second_deriv_bound_2.recursive_step_dim_drops ((T.base_change_along_field_ext K f).set_boundary E') hV' hcs' j h_j_le_e I₀' w_target)
      dim_formula
  have h_dim_lt : (substitute_boundary_subscheme T j hj I₀ E₀).dim < n :=
    lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops T hV hcs j hj I₀ E₀) hdim
  have h1 := hfe (substitute_boundary_subscheme T j hj I₀ E₀) h_intro_100 h_dim_lt K f E'' ha h_diag_result h_det_eq_4
  have hsq : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ (T.base_change_along_field_ext K f).scheme (pullback_fst_specialization_map T K f)
        (E'.get ⟨j, h_j_le_e⟩) hD ≫ (T.boundary.get ⟨j, hj⟩).subschemeι
      = (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ pullback_fst_specialization_map T K f :=
    comap_subscheme_morphism_commutes (pullback_fst_specialization_map T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) hD
  have fiber_product_construction : (((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').ideal.comap e
      = I₀'.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι := by
    have ceiling_quotient_formula := h_structural_axioms.comap_comap _ _ _ e
      (pullback_fst_specialization_map (substitute_boundary_subscheme T j hj I₀ E₀) K f)
      (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    have degree_formula_local_embedding_approximation := congrArg
      (fun (φ : (E'.get ⟨j, h_j_le_e⟩).subscheme ⟶ (substitute_boundary_subscheme T j hj I₀ E₀).scheme) =>
        (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap φ) hb
    have unit_shift_lemma := h_structural_axioms.comap_comap _ _ _
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ (T.base_change_along_field_ext K f).scheme (pullback_fst_specialization_map T K f)
        (E'.get ⟨j, h_j_le_e⟩) hD)
      (T.boundary.get ⟨j, hj⟩).subschemeι I₀
    have pair_four_eq_neg_2 := congrArg
      (fun (φ : (E'.get ⟨j, h_j_le_e⟩).subscheme ⟶ T.scheme) => I₀.comap φ) hsq
    have pair_five_eq_inv := h_structural_axioms.comap_comap _ _ _ (E'.get ⟨j, h_j_le_e⟩).subschemeι
      (pullback_fst_specialization_map T K f) I₀
    have bounded_isotropic_set_cardinality := congrArg
      (fun (I : (T.base_change_along_field_ext K f).scheme.IdealSheafData) =>
        I.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι) hI
    exact ceiling_quotient_formula.trans (degree_formula_local_embedding_approximation.trans (unit_shift_lemma.trans (pair_four_eq_neg_2.trans (pair_five_eq_inv.symm.trans bounded_isotropic_set_cardinality.symm))))
  have h_pullback_prop : ((((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').pullback_structure
        (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion) e).set_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
          (List.take (E'.length - 1) (w_target.eraseIdx j)))
      = substitute_boundary_subscheme ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e I₀' w_target :=
    congrArg (fun I => (T.base_change_along_field_ext K f).subst (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion) I
        (List.map (fun (D : (T.base_change_along_field_ext K f).scheme.IdealSheafData) =>
            D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
          (List.take (E'.length - 1) (w_target.eraseIdx j)))) fiber_product_construction
  have hbe : torsion_data.equivalent_non_top
      ((((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').pullback_structure
        (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion) e).boundary
      (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
        (List.take (E'.length - 1) (w_target.eraseIdx j))) := h_extra_bound_3.symm
  have hva : (((((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').pullback_structure
        (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion) e).set_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
          (List.take (E'.length - 1) (w_target.eraseIdx j)))).good_hypotheses := by
    rw [h_pullback_prop]; exact h_mem_set_6
  have iterated_deriv_eq : (((((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').pullback_structure
        (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion) e).set_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
          (List.take (E'.length - 1) (w_target.eraseIdx j)))).dim < n := by
    rw [h_pullback_prop]
    exact lt_of_lt_of_le
      (second_deriv_bound_2.recursive_step_dim_drops ((T.base_change_along_field_ext K f).set_boundary E') hV' hcs' j h_j_le_e I₀' w_target)
      dim_formula
  have h2 := @aeval_homogeneous_scaling_span_integrality_transcendence (((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'') h_diag_result h_det_eq_4
      (E'.get ⟨j, h_j_le_e⟩).subscheme
      ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion) e h_eq_7 h_e_double_prime hc
      (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
        (List.take (E'.length - 1) (w_target.eraseIdx j))) hbe hva iterated_deriv_eq
  have h4 : morphism_respects_complexes
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ (T.base_change_along_field_ext K f).scheme (pullback_fst_specialization_map T K f)
        (E'.get ⟨j, h_j_le_e⟩) hD)
      (L (((((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').pullback_structure
          (E'.get ⟨j, h_j_le_e⟩).subscheme
          ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion) e).set_boundary
          (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
            (List.take (E'.length - 1) (w_target.eraseIdx j))))).toblowup_sequence
      (L (substitute_boundary_subscheme T j hj I₀ E₀)).toblowup_sequence := by
    rw [← hb]
    exact h2.comp h1
  have h_measure_bound_4 : (L (((((substitute_boundary_subscheme T j hj I₀ E₀).base_change_along_field_ext K f).set_boundary E'').pullback_structure
        (E'.get ⟨j, h_j_le_e⟩).subscheme
        ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (T.base_change_along_field_ext K f).stratum_inclusion) e).set_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
          (List.take (E'.length - 1) (w_target.eraseIdx j))))).toblowup_sequence
      = (L (substitute_boundary_subscheme ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e I₀' w_target)).toblowup_sequence :=
    eq_of_heq (heq_to_of_eq L h_pullback_prop)
  exact (congrArg (fun t : blowup_sequence (E'.get ⟨j, h_j_le_e⟩).subscheme =>
      morphism_respects_complexes
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ (T.base_change_along_field_ext K f).scheme (pullback_fst_specialization_map T K f)
          (E'.get ⟨j, h_j_le_e⟩) hD) t (L (substitute_boundary_subscheme T j hj I₀ E₀)).toblowup_sequence) h_measure_bound_4).mp h4

theorem inductive_step_ideal_sheaf_boundary_tower (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (h_structural_axioms : structural_axioms_for_inductive_step.{u}) (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hfe : fiber_extension_property n L) (aeval_homogeneous_scaling_span_integrality_transcendence : smooth_surjective_base_change_property n L) (j : ℕ) :
    boundary_step_preservation n L j := by
  constructor
  · intro T hV hdim hO h_intro_var2 hj hcs K h_k_2 instC f E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e hcs'
      morphism_evaluation_at_points hZ'
    exact boundary_step_to_preservation hres second_deriv_bound_2 h_structural_axioms n L hfe aeval_homogeneous_scaling_span_integrality_transcendence j T hV hdim hj hcs K f E' hV' dim_formula
      h_j_le_e hcs' (boundary_element_comap_pullback T j hj K f E' h_j_le_e h_intro_134)
      (ideal_comap_identity T) (boundary_comap_identity T)
      (ideal_comap_identity ((T.base_change_along_field_ext K f).set_boundary E'))
      (boundary_comap_identity ((T.base_change_along_field_ext K f).set_boundary E'))
      (h_structural_axioms.h_axiom_3 T K f E')
      (h_structural_axioms.structural_axiom T j hj K f E' h_sup_le_sup h_intro_134 h_j_le_e)
      (second_deriv_bound_2.multiplicity_bound_3 T hV hO h_intro_var2 j hj morphism_evaluation_at_points)
      (second_deriv_bound_2.multiplicity_bound_3 ((T.base_change_along_field_ext K f).set_boundary E') hV' h_comap_bound h_remainder_19 j h_j_le_e hZ')
  · intro T hV hdim hO h_intro_var2 hj hcs K h_k_2 instC f E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e hcs'
      morphism_evaluation_at_points hZ'
    have hZ2 : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e ≠ ⊤ := by
      rw [hZ']
      exact h_structural_axioms.fiber_over_field_preserves_proper_ideal T K f (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) morphism_evaluation_at_points
    exact boundary_step_to_preservation hres second_deriv_bound_2 h_structural_axioms n L hfe aeval_homogeneous_scaling_span_integrality_transcendence j T hV hdim hj hcs K f E' hV' dim_formula
      h_j_le_e hcs' (boundary_element_comap_pullback T j hj K f E' h_j_le_e h_intro_134)
      (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj)
      (restricted_ideal_at_boundary_j ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e)
      (restricted_boundary_at_j ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e)
      (h_structural_axioms.inductive_step_axiom T hV hO j hj K f E' h_sup_le_sup h_j_le_e h_intro_134 hV' hZ')
      (h_structural_axioms.inductive_step_axiom_2 T hV hO j hj K f E' h_sup_le_sup h_j_le_e h_intro_134 hV' hZ')
      (second_deriv_bound_2.ih_statement T hV hO h_intro_var2 j hj morphism_evaluation_at_points)
      (second_deriv_bound_2.ih_statement ((T.base_change_along_field_ext K f).set_boundary E') hV' h_comap_bound h_remainder_19 j h_j_le_e hZ2)

theorem to_preservation_under_fiber_map
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u}) (base_change_compat : base_change_compatibility_ideal_sheaf_smooth_resolution.{u})
    (h_structural_axioms : structural_axioms_for_inductive_step.{u}) (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O) (j : ℕ)
    (h_degree_cond : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      ideal_sheaf_vanishing_set T.ideal T.mult ≠ ∅ → ideal_sheaf_boundary_tower.resolution_step_definition hres L j T hV hj)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E')
    (h_intro_134 : List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary)
    (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
    (dim_formula : ((T.base_change_along_field_ext K f).set_boundary E').dim ≤ n)
    (h_comap_bound : ((T.base_change_along_field_ext K f).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
    (h_remainder_19 : ((T.base_change_along_field_ext K f).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (h_j_le_e : j < E'.length) :
    morphism_respects_complexes (pullback_fst_specialization_map T K f)
      (((build_resolution_data hres).borel_apply_strict L j ((T.base_change_along_field_ext K f).set_boundary E')).toblowup_sequence)
      (((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence) :=
  base_change_relation_transfer hres second_deriv_bound_2 hbc base_change_compat n L j
    (inductive_step_ideal_sheaf_boundary_tower hres second_deriv_bound_2 h_structural_axioms n L
      (fiber_extension_from_inductive_hypothesis n L O hL)
      (smooth_base_change_from_inductive_hypothesis n L O hL) j)
    h_degree_cond T hV hdim hO h_intro_var2 hj K f E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e

theorem preservation_under_fiber_map
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u}) (base_change_compat : base_change_compatibility_ideal_sheaf_smooth_resolution.{u})
    (h_structural_axioms : structural_axioms_for_inductive_step.{u}) (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O) (j : ℕ)
    (h_degree_cond : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (hj : j < T.boundary.length),
      T.dim ≤ n → T.multiplicity_bound_torsion_data_pullback_tower → T.finite_type_multiplicity_condition hV.locally_finite_type_13 →
      ideal_sheaf_vanishing_set T.ideal T.mult ≠ ∅ → ideal_sheaf_boundary_tower.resolution_step_definition hres L j T hV hj)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (T.base_change_along_field_ext K f).boundary E')
    (h_intro_134 : List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary)
    (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
    (dim_formula : ((T.base_change_along_field_ext K f).set_boundary E').dim ≤ n)
    (h_comap_bound : ((T.base_change_along_field_ext K f).set_boundary E').multiplicity_bound_torsion_data_pullback_tower)
    (h_remainder_19 : ((T.base_change_along_field_ext K f).set_boundary E').finite_type_multiplicity_condition hV'.locally_finite_type_13)
    (h_j_le_e : j < E'.length) :
    stratification_lift (pullback_fst_specialization_map T K f)
      (((build_resolution_data hres).borel_apply_strict L j ((T.base_change_along_field_ext K f).set_boundary E')).toblowup_sequence)
      (((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence) :=
  base_change_strong_relation_transfer hres second_deriv_bound_2 hbc base_change_compat n L j
    (inductive_step_ideal_sheaf_boundary_tower hres second_deriv_bound_2 h_structural_axioms n L
      (fiber_extension_from_inductive_hypothesis n L O hL)
      (smooth_base_change_from_inductive_hypothesis n L O hL) j)
    h_degree_cond
    (fun S hS h_sum_in_span h_formally_smooth_8 h_last_hyp_4 h_mem_filter_10 i hi =>
      alt_boundary_step_support_nonempty hres second_deriv_bound_2 n L O hL j S hS h_sum_in_span h_formally_smooth_8 h_last_hyp_4 h_mem_filter_10 i hi)
    (fun _Y s hs => blowup_sequence.cover_refinement_exists s hs)
    T hV hdim hO h_intro_var2 hj K f E' h_sup_le_sup h_intro_134 hV' dim_formula h_comap_bound h_remainder_19 h_j_le_e

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution
