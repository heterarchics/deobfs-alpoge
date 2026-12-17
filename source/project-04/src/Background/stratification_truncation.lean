import Mathlib
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.list_take_sheaf_equiv
import Background.boundary_resolution_tower
import Background.resolution_divisor_condition
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.resolution_sheaf_data
import Background.diagram_morphism_tower
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

namespace ideal_sheaf_smooth_resolution

def inductive_hypothesis_dim_lt_n (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop :=
  ∀ (T : torsion_data.{u}), T.good_hypotheses → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      ∀ (E' : List Y.IdealSheafData),
        torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
        ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
        ((T.pullback_structure Y q h).set_boundary E').dim < n →
        stratification_lift h (L ((T.pullback_structure Y q h).set_boundary E')).toblowup_sequence
          (L T).toblowup_sequence

theorem inductive_hypothesis_from_measure (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O) : inductive_hypothesis_dim_lt_n n L := by
  intro T hV hdim Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' h_sup_le_sup hV' dim_formula
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  exact hL.inductive_step_bound T hV hdim Y q h hq E' h_sup_le_sup hV' dim_formula

theorem empty_boundary_base_case (X X' : Scheme.{u}) (φ : X' ⟶ X) (B' : blowup_sequence X')
    (B : blowup_sequence X) (hB' : B'.length = 0) (hB : B.length = 0) : stratification_lift φ B' B := by
  unfold stratification_lift
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.stratum_inclusion 0))).symm
    | succ k => exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi
    rw [hB'] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i k hk hik
    rw [hB'] at hk
    exact absurd hik (by omega)
  · exact hB.symm
  · intro i hi
    rw [hB] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · rintro (_ | k) hi
    · show (B'.isoZero ≪≫ (asIso (Limits.pullback.fst φ (B.stratum_inclusion 0))).symm).hom ≫
          Limits.pullback.fst φ (B.stratum_inclusion 0) = B'.stratum_inclusion 0
      simp [blowup_sequence.tower_iso_zero_at_zero]
    · exact absurd hi (by rw [hB']; exact Nat.not_succ_le_zero k)
  · intro i hi _
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (by rw [hB']; exact Nat.not_lt_zero i)

private theorem stratification_truncation_eq_ideal_sheaf_smooth_resolution_2 {X : Scheme.{u}} (s : blowup_sequence X) :
    ∀ (j i : ℕ) (h : i ≤ j), (scheme_tower.to_diagram s).to_sphereLike.val_tendsto_inf h = s.val_tendsto_inf h := by
  intro j
  induction j with
  | zero =>
    intro i h
    have hi : i = 0 := Nat.le_zero.mp h
    subst hi
    exact (blowup_sequence.cosimplicial_object_transition_refl_id _ h).trans (blowup_sequence.cosimplicial_object_transition_refl_id s h).symm
  | succ k ih =>
    intro i h
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · subst heq
      exact (blowup_sequence.cosimplicial_object_transition_refl_id _ h).trans (blowup_sequence.cosimplicial_object_transition_refl_id s h).symm
    · have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      have hb : (scheme_tower.to_diagram s).to_sphereLike.val_tendsto_inf (Nat.le_succ k) = s.val_tendsto_inf (Nat.le_succ k) := by
        have e1 : (scheme_tower.to_diagram s).to_sphereLike.blowup_sequence_step k = s.blowup_sequence_step k :=
          (scheme_tower.to_sphereLike_map (scheme_tower.to_diagram s) k).trans (scheme_tower.shift_map_eq_original_map s k)
        exact ((blowup_sequence.cosimplicial_object_succ_transition _ k).symm.trans e1).trans
          (blowup_sequence.cosimplicial_object_succ_transition s k)
      have eval_fst_ring_hom : (scheme_tower.to_diagram s).to_sphereLike.val_tendsto_inf h
          = (scheme_tower.to_diagram s).to_sphereLike.val_tendsto_inf (Nat.le_succ k) ≫
            (scheme_tower.to_diagram s).to_sphereLike.val_tendsto_inf hik :=
        (blowup_sequence.cosimplicial_object_transition_compose _ hik (Nat.le_succ k)).symm
      have E2 : s.val_tendsto_inf h = s.val_tendsto_inf (Nat.le_succ k) ≫ s.val_tendsto_inf hik :=
        (blowup_sequence.cosimplicial_object_transition_compose s hik (Nat.le_succ k)).symm
      have c1 := congrArg (fun g => g ≫ (scheme_tower.to_diagram s).to_sphereLike.val_tendsto_inf hik) hb
      have c2 := congrArg (fun g => s.val_tendsto_inf (Nat.le_succ k) ≫ g) (ih i hik)
      exact eval_fst_ring_hom.trans ((c1.trans c2).trans E2.symm)

private theorem stratification_truncation_eq_2 {X : Scheme.{u}} (s : blowup_sequence X) {i j : ℕ} (h : i ≤ j) :
    (scheme_tower.to_diagram s).to_sphereLike.val_tendsto_inf h = s.val_tendsto_inf h :=
  stratification_truncation_eq_ideal_sheaf_smooth_resolution_2 s j i h

private theorem stratification_truncation_eq_ideal_sheaf_smooth_resolution_3 {X : Scheme.{u}} (s : blowup_sequence X) :
    (scheme_tower.to_diagram s).to_sphereLike.is_scalar_tower_map = s.is_scalar_tower_map := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  have hf : (homOfLE (leOfHom f.unop)).op = f :=
    congrArg (fun g => Quiver.Hom.op g) (homOfLE_leOfHom f.unop)
  have h1 : (scheme_tower.to_diagram s).to_sphereLike.is_scalar_tower_map.map f
      = (scheme_tower.to_diagram s).to_sphereLike.val_tendsto_inf (leOfHom f.unop) := by
    rw [blowup_sequence.cosimplicial_object_transition_compat, hf]
  have h2 : s.is_scalar_tower_map.map f = s.val_tendsto_inf (leOfHom f.unop) := by
    rw [blowup_sequence.cosimplicial_object_transition_compat, hf]
  have key : (scheme_tower.to_diagram s).to_sphereLike.is_scalar_tower_map.map f = s.is_scalar_tower_map.map f :=
    h1.trans ((stratification_truncation_eq_2 s (leOfHom f.unop)).trans h2.symm)
  have fiber_product_construction : s.is_scalar_tower_map.map f
      = 𝟙 (s.is_scalar_tower_map.obj a) ≫ s.is_scalar_tower_map.map f ≫ 𝟙 (s.is_scalar_tower_map.obj b) := by
    simp
  exact key.trans fiber_product_construction

private theorem stratification_uniqueness {X : Scheme.{u}} (s t : blowup_sequence X)
    (ht : s.is_scalar_tower_map = t.is_scalar_tower_map) (hl : s.length = t.length)
    (hiso : HEq s.isoZero t.isoZero) (hc : HEq s.center t.center) : s = t := by
  obtain ⟨l₁, F, i₁, c₁, b₁⟩ := s
  obtain ⟨l₂, G, i₂, c₂, b₂⟩ := t
  have hl' : l₁ = l₂ := hl
  have ht' : F = G := ht
  subst hl'
  subst ht'
  have i1_heq_i2 : HEq i₁ i₂ := hiso
  have hc' : HEq c₁ c₂ := hc
  obtain rfl := eq_of_heq i1_heq_i2
  obtain rfl := eq_of_heq hc'
  rfl

private theorem stratification_truncation_identity {X : Scheme.{u}} (s : blowup_sequence X) :
    (scheme_tower.to_diagram s).to_sphereLike = s :=
  stratification_uniqueness _ _ (stratification_truncation_eq_ideal_sheaf_smooth_resolution_3 s) rfl (HEq.refl _) (HEq.refl _)

theorem relation_preserved_under_morphism (A B : torsion_data.{u})
    (φ : A.scheme ⟶ B.scheme) (sc_from_ack_two : A.tower_data_type) (filter_bilinear_form_step : B.tower_data_type)
    (hs : stratification_lift φ sc_from_ack_two.toblowup_sequence filter_bilinear_form_step.toblowup_sequence) :
    stratification_lift φ (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data sc_from_ack_two).toscheme_tower.to_sphereLike
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data filter_bilinear_form_step).toscheme_tower.to_sphereLike := by
  have hA : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data sc_from_ack_two).toscheme_tower.to_sphereLike = sc_from_ack_two.toblowup_sequence :=
    stratification_truncation_identity _
  have hB : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data filter_bilinear_form_step).toscheme_tower.to_sphereLike = filter_bilinear_form_step.toblowup_sequence :=
    stratification_truncation_identity _
  rw [hA, hB]
  exact hs

private theorem triangulated_mk_ideal_eq {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ} {E : List X.IdealSheafData}
    {I₁ I₂ : X.IdealSheafData} (hI : I₁ = I₂) :
    (@torsion_data.mk k inst X p I₁ m E) = (@torsion_data.mk k inst X p I₂ m E) := by
  rw [hI]

private theorem relation_respects_heq (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    {X : Scheme.{u}} (B : blowup_sequence X) (S S' : torsion_data.{u}) (hS : S = S')
    (φ : S.scheme ⟶ X) (φ' : S'.scheme ⟶ X) (hφ : HEq φ φ')
    (hpb : stratification_lift φ (L S).toblowup_sequence B) :
    stratification_lift φ' (L S').toblowup_sequence B := by
  subst hS
  have hee : φ = φ' := eq_of_heq hφ
  subst hee
  exact hpb

private theorem boundary_modification_relation_transfer (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : inductive_hypothesis_dim_lt_n n L) (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u})
    (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    (aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth h) (hq : h ≫ T.stratum_inclusion = q)
    (E' : List Y.IdealSheafData) (h_j_le_e : j < E'.length)
    (hD : E'.get ⟨j, h_j_le_e⟩ = (T.boundary.get ⟨j, hj⟩).comap h)
    (I₀' : Y.IdealSheafData) (w_target : List Y.IdealSheafData)
    (hI : I₀' = I₀.comap h)
    (q_exists : torsion_data.equivalent_non_top
      (List.take (E'.length - 1) (w_target.eraseIdx j))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (h_moment_condition : (ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses)
    (h_sum_in_span : (ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).dim < n)
    (h_substitute_boundary : (ideal_sheaf_boundary_tower.substitute_boundary_subscheme ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e
      I₀' w_target).good_hypotheses)
    (h_substitute_boundary_2 : (ideal_sheaf_boundary_tower.substitute_boundary_subscheme ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e
      I₀' w_target).dim < n) :
    stratification_lift (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD)
      (L (ideal_sheaf_boundary_tower.substitute_boundary_subscheme ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e
        I₀' w_target)).toblowup_sequence
      (L (ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀)).toblowup_sequence := by
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  have char_coeff_nonneg : AlgebraicGeometry.Smooth
      (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD) :=
    hbc.smooth_pullback_base_change T.scheme Y (T.boundary.get ⟨j, hj⟩).subscheme
      (E'.get ⟨j, h_j_le_e⟩).subscheme (T.boundary.get ⟨j, hj⟩).subschemeι
      (E'.get ⟨j, h_j_le_e⟩).subschemeι h
      (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD)
      ((hbc.subscheme_comap_is_pullback T.scheme Y h (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, h_j_le_e⟩) hD).flip) aeval_homogeneous_scaling_span_integrality_transcendence
  have hic : (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι = (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ h :=
    ideal_sheaf_boundary_tower.comap_subscheme_morphism_commutes h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) hD
  have a1 : (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD) ≫
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion)
      = ((ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD) ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.stratum_inclusion :=
    (Category.assoc _ _ _).symm
  have a2 : ((ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD) ≫
      (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.stratum_inclusion
      = ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ h) ≫ T.stratum_inclusion :=
    congrArg (fun g => g ≫ T.stratum_inclusion) hic
  have a3 : ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ h) ≫ T.stratum_inclusion
      = (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (h ≫ T.stratum_inclusion) := Category.assoc _ _ _
  have a_le_t_minus_invR_times_J_with_Q : (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ (h ≫ T.stratum_inclusion)
      = (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q :=
    congrArg (fun g => (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ g) hq
  have hq₀ : (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD) ≫
      (ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).stratum_inclusion
      = (E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q :=
    a1.trans (a2.trans (a3.trans a_le_t_minus_invR_times_J_with_Q))
  have h_intro_var_6 : ((ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).ideal).comap
      (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD)
      = I₀'.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι := by
    rw [hI]
    exact ideal_sheaf_boundary_tower.comap_subscheme_morphism_comap_compat h (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_j_le_e⟩) hD I₀
  have heq : (((ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).pullback_structure
        (E'.get ⟨j, h_j_le_e⟩).subscheme ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
        (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD)).set_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
          (List.take (E'.length - 1) (w_target.eraseIdx j))))
      = ideal_sheaf_boundary_tower.substitute_boundary_subscheme ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e I₀' w_target :=
    triangulated_mk_ideal_eq h_intro_var_6
  have h_equiv_non_top_2 : torsion_data.equivalent_non_top
      (((ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).pullback_structure
        (E'.get ⟨j, h_j_le_e⟩).subscheme ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
        (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD)).boundary)
      (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
        (List.take (E'.length - 1) (w_target.eraseIdx j))) :=
    (ideal_sheaf_boundary_tower.comap_preserves_relation h (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, h_j_le_e⟩) hD (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (w_target.eraseIdx j)) q_exists).symm
  have v_bound : ((((ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).pullback_structure
        (E'.get ⟨j, h_j_le_e⟩).subscheme ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
        (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD)).set_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
          (List.take (E'.length - 1) (w_target.eraseIdx j))))).good_hypotheses := by
    rw [heq]; exact h_substitute_boundary
  have hd₀ : ((((ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).pullback_structure
        (E'.get ⟨j, h_j_le_e⟩).subscheme ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
        (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD)).set_boundary
        (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
          (List.take (E'.length - 1) (w_target.eraseIdx j))))).dim < n := by
    rw [heq]; exact h_substitute_boundary_2
  have log_bound := hL (ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀) h_moment_condition h_sum_in_span
    (E'.get ⟨j, h_j_le_e⟩).subscheme ((E'.get ⟨j, h_j_le_e⟩).subschemeι ≫ q)
    (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD) hq₀
    (List.map (fun D => D.comap (E'.get ⟨j, h_j_le_e⟩).subschemeι)
      (List.take (E'.length - 1) (w_target.eraseIdx j))) h_equiv_non_top_2 v_bound hd₀
  exact relation_respects_heq L
    (L (ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀)).toblowup_sequence _ _ heq _ _
    (HEq.refl (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 T j hj I₀ E₀ Y h (E'.get ⟨j, h_j_le_e⟩) hD)) log_bound

theorem boundary_indexed_property_under_resolution
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u})
    (hdt : ideal_sheaf_boundary_tower.boundary_comap_preservation.{u})
    (n : ℕ) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) (hL : inductive_hypothesis_dim_lt_n n L) :
    ideal_sheaf_boundary_tower.inductive_step_resolution_data n L j := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hV hdim hO h_intro_var2 hj hcs Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' h_sup_le_sup h_intro_94 hV' dim_formula h_comap_bound h_remainder_14 h_j_le_e hcs' morphism_evaluation_at_points hZc
      hZ'
    have := aeval_homogeneous_scaling_span_integrality_transcendence
    have hIc : ideal_sheaf_boundary_tower.ideal_comap_identity ((T.pullback_structure Y q h).set_boundary E')
        = (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj).comap h := by
      rw [ideal_sheaf_boundary_tower.pullback_eq_comap T Y q h E']
      exact (hdt.trivial_when_comap_top T hV hO j hj Y h hZc).symm
    have h_special_derivation : torsion_data.equivalent_non_top
        (List.take (E'.length - 1)
          ((ideal_sheaf_boundary_tower.boundary_comap_identity ((T.pullback_structure Y q h).set_boundary E')).eraseIdx j))
        (List.map (fun D => D.comap h)
          (List.take (T.boundary.length - 1)
            ((ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj).eraseIdx j))) :=
      (ideal_sheaf_boundary_tower.boundary_erase_preserved T j hj Y q h E' h_sup_le_sup h_intro_94 h_j_le_e).trans
        (hdt.boundary_erase_eq_when_comap_top T hV j hj Y h hZc).symm
    exact boundary_modification_relation_transfer n L hL hbc T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
      (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' h_j_le_e
      (ideal_sheaf_boundary_tower.boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_94)
      (ideal_sheaf_boundary_tower.ideal_comap_identity ((T.pullback_structure Y q h).set_boundary E'))
      (ideal_sheaf_boundary_tower.boundary_comap_identity ((T.pullback_structure Y q h).set_boundary E'))
      hIc h_special_derivation
      (second_deriv_bound_2.ih_statement T hV hO h_intro_var2 j hj morphism_evaluation_at_points)
      (lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops T hV hcs j hj
        (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)) hdim)
      (second_deriv_bound_2.multiplicity_bound_3 ((T.pullback_structure Y q h).set_boundary E') hV' h_comap_bound h_remainder_14 j h_j_le_e hZ')
      (lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops ((T.pullback_structure Y q h).set_boundary E')
        hV' hcs' j h_j_le_e
        (ideal_sheaf_boundary_tower.ideal_comap_identity ((T.pullback_structure Y q h).set_boundary E'))
        (ideal_sheaf_boundary_tower.boundary_comap_identity ((T.pullback_structure Y q h).set_boundary E'))) dim_formula)
  · intro T hV hdim hO h_intro_var2 hj hcs Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' h_sup_le_sup h_intro_94 hV' dim_formula h_comap_bound h_remainder_14 h_j_le_e hcs' morphism_evaluation_at_points hZ'
    have := aeval_homogeneous_scaling_span_integrality_transcendence
    exact boundary_modification_relation_transfer n L hL hbc T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
      (ideal_sheaf_boundary_tower.boundary_comap_identity T) Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' h_j_le_e
      (ideal_sheaf_boundary_tower.boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_94)
      (ideal_sheaf_boundary_tower.ideal_comap_identity ((T.pullback_structure Y q h).set_boundary E'))
      (ideal_sheaf_boundary_tower.boundary_comap_identity ((T.pullback_structure Y q h).set_boundary E'))
      (ideal_sheaf_boundary_tower.pullback_eq_comap T Y q h E')
      (ideal_sheaf_boundary_tower.boundary_erase_preserved T j hj Y q h E' h_sup_le_sup h_intro_94 h_j_le_e)
      (second_deriv_bound_2.multiplicity_bound_3 T hV hO h_intro_var2 j hj morphism_evaluation_at_points)
      (lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops T hV hcs j hj
        (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T)) hdim)
      (second_deriv_bound_2.multiplicity_bound_3 ((T.pullback_structure Y q h).set_boundary E') hV' h_comap_bound h_remainder_14 j h_j_le_e hZ')
      (lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops ((T.pullback_structure Y q h).set_boundary E')
        hV' hcs' j h_j_le_e
        (ideal_sheaf_boundary_tower.ideal_comap_identity ((T.pullback_structure Y q h).set_boundary E'))
        (ideal_sheaf_boundary_tower.boundary_comap_identity ((T.pullback_structure Y q h).set_boundary E'))) dim_formula)
  · intro T hV hdim hO h_intro_var2 hj hcs Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' h_sup_le_sup h_intro_94 hV' dim_formula h_comap_bound h_remainder_14 h_j_le_e hcs' morphism_evaluation_at_points hZc
      hZ'
    have := aeval_homogeneous_scaling_span_integrality_transcendence
    have sum_coeff : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e ≠ ⊤ := by
      rw [hZ']; exact hZc
    exact boundary_modification_relation_transfer n L hL hbc T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
      (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' h_j_le_e
      (ideal_sheaf_boundary_tower.boundary_get_eq_comap T j hj Y q h E' h_j_le_e h_intro_94)
      (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)
      (ideal_sheaf_boundary_tower.restricted_boundary_at_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)
      (hbc.good_hypotheses_3 T hV Y q h hq E' h_sup_le_sup j hj h_j_le_e h_intro_94 hV' hO hZ')
      (hbc.good_hypotheses_2 T hV Y q h hq E' h_sup_le_sup j hj h_j_le_e h_intro_94 hV' hO hZ')
      (second_deriv_bound_2.ih_statement T hV hO h_intro_var2 j hj morphism_evaluation_at_points)
      (lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops T hV hcs j hj
        (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj)) hdim)
      (second_deriv_bound_2.ih_statement ((T.pullback_structure Y q h).set_boundary E') hV' h_comap_bound h_remainder_14 j h_j_le_e sum_coeff)
      (lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops ((T.pullback_structure Y q h).set_boundary E')
        hV' hcs' j h_j_le_e
        (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)
        (ideal_sheaf_boundary_tower.restricted_boundary_at_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e)) dim_formula)

theorem boundary_property_via_ordering
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (hbc : ideal_sheaf_boundary_tower.resolution_inductive_hypotheses.{u})
    (hdt : ideal_sheaf_boundary_tower.boundary_comap_preservation.{u})
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hL : tower_induction_hypothesis (fun d => d < n) L O) (j : ℕ) :
    ideal_sheaf_boundary_tower.inductive_step_resolution_data n L j :=
  boundary_indexed_property_under_resolution hres second_deriv_bound_2 hbc hdt n L j
    (inductive_hypothesis_from_measure n L O hL)

theorem smooth_base_change_boundary_property (hres : existence_of_factorization_through_closed_immersion.{u})
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ)
    (h_deriv_formula : ∀ (T : torsion_data.{u}) (_hV : T.good_hypotheses) (_hj : j < T.boundary.length)
      (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h],
      h ≫ T.stratum_inclusion = q →
      ∀ (E' : List Y.IdealSheafData),
        ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
        (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty →
        ideal_sheaf_vanishing_set ((T.pullback_structure Y q h).set_boundary E').ideal T.mult = ∅ →
        ∀ (B' : blowup_sequence Y), B'.length = 0 →
          stratification_lift h B' (((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence)) :
    ideal_sheaf_boundary_tower.base_case_resolution_data hres L j :=
  { base_case_data := h_deriv_formula
    empty_boundary_base_case := fun X X' φ B' B hB' hB =>
      empty_boundary_base_case X X' φ B' B hB' hB
    resolution_2 := fun A B φ sc_from_ack_two filter_bilinear_form_step hs =>
      relation_preserved_under_morphism A B φ sc_from_ack_two filter_bilinear_form_step hs }

end ideal_sheaf_smooth_resolution
