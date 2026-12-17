import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.list_take_sheaf_equiv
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

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem map_comap_identity_is_self (X : Scheme.{u}) (E : List X.IdealSheafData) :
    E.map (fun D => D.comap (𝟙 X)) = E := by
  induction E with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Scheme.IdealSheafData.comap_id, ih]

theorem ideal_sheaf_data_eq_implies_comap_id_eq {X : Scheme.{u}} (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (heq : E₁.get ⟨j₁, hj₁⟩ = E₂.get ⟨j₂, hj₂⟩) :
    E₂.get ⟨j₂, hj₂⟩ = (E₁.get ⟨j₁, hj₁⟩).comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id, heq]

private theorem ideal_sheaf_data_eq_implies_comap_id {X : Scheme.{u}} {A B : X.IdealSheafData} (h : A = B) :
    A = B.comap (𝟙 X) := by
  rw [Scheme.IdealSheafData.comap_id]; exact h

private theorem list_rel_preserved_under_comap_id_map {X : Scheme.{u}} {A B : List X.IdealSheafData}
    (h : torsion_data.equivalent_non_top A B) :
    torsion_data.equivalent_non_top A (B.map fun D => D.comap (𝟙 X)) := by
  rw [map_comap_identity_is_self]; exact h

private theorem list_append_get_head_of_tail {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData)
    (h : E₁.length < (E₁ ++ D :: E₂).length) :
    (E₁ ++ D :: E₂).get ⟨E₁.length, h⟩ = D := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => exact ih _

private theorem erase_idx_cons {X : Scheme.{u}} (E₁ : List X.IdealSheafData)
    (D : X.IdealSheafData) (E₂ : List X.IdealSheafData) :
    (E₁ ++ D :: E₂).eraseIdx E₁.length = E₁ ++ E₂ := by
  induction E₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

private theorem smooth_surjective_implies_relation {X : Scheme.{u}} (A B : blowup_sequence X)
    (h : morphism_respects_complexes (𝟙 X) A B) : A.filtration_isomorphic B := by
  unfold morphism_respects_complexes at h
  obtain ⟨hlen, σ, h0, hpb, hc⟩ := h
  have hiso : ∀ (i : ℕ) (hi : i ≤ A.length), IsIso (σ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hh : σ 0 hi = A.isoZero.hom ≫ B.isoZero.inv := by
          rw [Iso.eq_comp_inv]
          simpa using h0
        rw [hh]
        infer_instance
    | succ k ih =>
        intro hi
        have hk : k < A.length := hi
        exact (hpb k hk).isIso_fst_of_isIso (ih (le_of_lt hk))
  unfold blowup_sequence.filtration_isomorphic
  exact ⟨hlen, fun i hi => @asIso Scheme _ _ _ (σ i hi) (hiso i hi), by simpa using h0,
    fun i hi => (hpb i hi).w, fun i hi => (hc i hi).symm⟩

namespace ideal_sheaf_boundary_tower

theorem boundary_lookup_congruence (T : torsion_data.{u})
    (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ)
    (hj₂ : j₂ < L₂.length) (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₁) j₁ hj₁ = boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₂) j₂ hj₂ := by
  rw [boundary_step_equals_boundary_ideal (T.set_boundary L₁) j₁ hj₁,
    boundary_step_equals_boundary_ideal (T.set_boundary L₂) j₂ hj₂]
  show boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_3 T.ideal T.mult (L₁.get ⟨j₁, hj₁⟩)
      = boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_3 T.ideal T.mult (L₂.get ⟨j₂, hj₂⟩)
  rw [heq]

structure inductive_hypothesis_bundle_ideal_sheaf_boundary_tower : Prop where
  smooth_identity : ∀ X : Scheme.{u}, AlgebraicGeometry.Smooth (𝟙 X)
  surjective_id : ∀ X : Scheme.{u}, AlgebraicGeometry.Surjective (𝟙 X)
  ideal_sheaf_data_index_independence :
    ∀ (T : torsion_data.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      restricted_ideal_at_boundary_j (T.set_boundary L₂) j₂ hj₂ = restricted_ideal_at_boundary_j (T.set_boundary L₁) j₁ hj₁
  ideal_sheaf_data_erase_consistency :
    ∀ (T : torsion_data.{u}) (L₁ L₂ : List T.scheme.IdealSheafData) (j₁ : ℕ)
      (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      torsion_data.equivalent_non_top (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      torsion_data.equivalent_non_top
        (List.take (L₂.length - 1) ((restricted_boundary_at_j (T.set_boundary L₂) j₂ hj₂).eraseIdx j₂))
        (List.take (L₁.length - 1) ((restricted_boundary_at_j (T.set_boundary L₁) j₁ hj₁).eraseIdx j₁))

private theorem relation_preserved_under_smooth_morphism (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O)
    (S : torsion_data.{u}) (j : ℕ) (hj : j < S.boundary.length)
    (I₀ : S.scheme.IdealSheafData) (E₀ : List S.scheme.IdealSheafData)
    (D' : S.scheme.IdealSheafData)
    (ψ : D'.subscheme ⟶ (substitute_boundary_subscheme S j hj I₀ E₀).scheme)
    [AlgebraicGeometry.Smooth ψ] [AlgebraicGeometry.Surjective ψ]
    (hq : ψ ≫ (substitute_boundary_subscheme S j hj I₀ E₀).stratum_inclusion = D'.subschemeι ≫ S.stratum_inclusion)
    (I₀' : S.scheme.IdealSheafData) (F : List S.scheme.IdealSheafData)
    (fiber_product_construction : (I₀.comap (S.boundary.get ⟨j, hj⟩).subschemeι).comap ψ = I₀'.comap D'.subschemeι)
    (h_sup_le_sup : torsion_data.equivalent_non_top
      (List.map (fun diophantine_approx_class => diophantine_approx_class.comap ψ)
        (List.map (fun diophantine_approx_class => diophantine_approx_class.comap (S.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (S.boundary.length - 1) (E₀.eraseIdx j))))
      (List.map (fun diophantine_approx_class => diophantine_approx_class.comap D'.subschemeι) F))
    (hV₁ : (substitute_boundary_subscheme S j hj I₀ E₀).good_hypotheses)
    (hd₁ : (substitute_boundary_subscheme S j hj I₀ E₀).dim < n)
    (hV₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.stratum_inclusion) (I₀'.comap D'.subschemeι)
      (List.map (fun diophantine_approx_class => diophantine_approx_class.comap D'.subschemeι) F)).good_hypotheses)
    (hd₂ : (S.subst D'.subscheme (D'.subschemeι ≫ S.stratum_inclusion) (I₀'.comap D'.subschemeι)
      (List.map (fun diophantine_approx_class => diophantine_approx_class.comap D'.subschemeι) F)).dim < n) :
    morphism_respects_complexes ψ
      (L (S.subst D'.subscheme (D'.subschemeι ≫ S.stratum_inclusion) (I₀'.comap D'.subschemeι)
        (List.map (fun diophantine_approx_class => diophantine_approx_class.comap D'.subschemeι) F))).toblowup_sequence
      (L (substitute_boundary_subscheme S j hj I₀ E₀)).toblowup_sequence := by
  rw [← fiber_product_construction] at hV₂ hd₂ ⊢
  have h_equiv_non_top_4 : torsion_data.equivalent_non_top
      ((substitute_boundary_subscheme S j hj I₀ E₀).pullback_structure D'.subscheme
        (D'.subschemeι ≫ S.stratum_inclusion) ψ).boundary
      (List.map (fun diophantine_approx_class => diophantine_approx_class.comap D'.subschemeι) F) := h_sup_le_sup
  have h_pullback_eq : (((substitute_boundary_subscheme S j hj I₀ E₀).pullback_structure D'.subscheme
      (D'.subschemeι ≫ S.stratum_inclusion) ψ).set_boundary
      (List.map (fun diophantine_approx_class => diophantine_approx_class.comap D'.subschemeι) F)).good_hypotheses := hV₂
  have factorial_smul_divided_power : (((substitute_boundary_subscheme S j hj I₀ E₀).pullback_structure D'.subscheme
      (D'.subschemeι ≫ S.stratum_inclusion) ψ).set_boundary
      (List.map (fun diophantine_approx_class => diophantine_approx_class.comap D'.subschemeι) F)).dim < n := hd₂
  exact hL.h_inductive_step_5 (substitute_boundary_subscheme S j hj I₀ E₀) hV₁ hd₁ D'.subscheme
    (D'.subschemeι ≫ S.stratum_inclusion) ψ hq (List.map (fun diophantine_approx_class => diophantine_approx_class.comap D'.subschemeι) F)
    h_equiv_non_top_4 h_pullback_eq factorial_smul_divided_power

theorem relation_preserved_under_identity_with_matching_entries
    (hbc : resolution_inductive_hypotheses.{u}) (h_approx_cond_2 : inductive_hypothesis_bundle_ideal_sheaf_boundary_tower.{u})
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hL : tower_induction_hypothesis (fun d => d < n) L O)
    (T : torsion_data.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : T.scheme.IdealSheafData) (w_target : List T.scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (𝟙 T.scheme))
    (hE : torsion_data.equivalent_non_top
      (List.take (L₂.length - 1) (w_target.eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) (E₀.eraseIdx j₁))))
    (hV₁ : (substitute_boundary_subscheme (T.set_boundary L₁) j₁ hj₁ I₀ E₀).good_hypotheses)
    (hd₁ : (substitute_boundary_subscheme (T.set_boundary L₁) j₁ hj₁ I₀ E₀).dim < n)
    (hV₂ : (substitute_boundary_subscheme (T.set_boundary L₂) j₂ hj₂ I₀' w_target).good_hypotheses)
    (hd₂ : (substitute_boundary_subscheme (T.set_boundary L₂) j₂ hj₂ I₀' w_target).dim < n) :
    morphism_respects_complexes
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) (ideal_sheaf_data_eq_implies_comap_id_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (substitute_boundary_subscheme (T.set_boundary L₂) j₂ hj₂ I₀' w_target)).toblowup_sequence
      (L (substitute_boundary_subscheme (T.set_boundary L₁) j₁ hj₁ I₀ E₀)).toblowup_sequence := by
  have hD : L₂.get ⟨j₂, hj₂⟩ = (L₁.get ⟨j₁, hj₁⟩).comap (𝟙 T.scheme) :=
    ideal_sheaf_data_eq_implies_comap_id_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq
  have h_smooth_33 : AlgebraicGeometry.Smooth (𝟙 T.scheme) := h_approx_cond_2.smooth_identity T.scheme
  have identity_surjective : AlgebraicGeometry.Surjective (𝟙 T.scheme) := h_approx_cond_2.surjective_id T.scheme
  have hsq := boundary_pullback_is_pullback hbc (T.set_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme
    (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩) hD
  have h_smooth_12 : AlgebraicGeometry.Smooth
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    hbc.smooth_pullback_base_change T.scheme T.scheme
      ((T.set_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.set_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) hsq.flip h_smooth_33
  have hsur : AlgebraicGeometry.Surjective
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) :=
    @surjective_of_pullback T.scheme T.scheme
      ((T.set_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subscheme (L₂.get ⟨j₂, hj₂⟩).subscheme
      ((T.set_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι (L₂.get ⟨j₂, hj₂⟩).subschemeι
      (𝟙 T.scheme)
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) identity_surjective hsq.flip
  have hw : (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.set_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι := by
    simpa using hsq.w
  have h2 : ((boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
        (L₂.get ⟨j₂, hj₂⟩) hD) ≫ ((T.set_boundary L₁).boundary.get ⟨j₁, hj₁⟩).subschemeι)
        ≫ (T.set_boundary L₁).stratum_inclusion
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.set_boundary L₁).stratum_inclusion :=
    congrArg (fun f => f ≫ (T.set_boundary L₁).stratum_inclusion) hw
  have hq : (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) ≫ (substitute_boundary_subscheme (T.set_boundary L₁) j₁ hj₁ I₀ E₀).stratum_inclusion
      = (L₂.get ⟨j₂, hj₂⟩).subschemeι ≫ (T.set_boundary L₁).stratum_inclusion :=
    (Category.assoc _ _ _).symm.trans h2
  refine @relation_preserved_under_smooth_morphism n L O hL (T.set_boundary L₁) j₁ hj₁ I₀ E₀
    (L₂.get ⟨j₂, hj₂⟩)
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ I₀ E₀ T.scheme (𝟙 T.scheme)
      (L₂.get ⟨j₂, hj₂⟩) hD) h_smooth_12 hsur hq I₀'
    (List.take (L₂.length - 1) (w_target.eraseIdx j₂)) ?_ ?_ hV₁ hd₁ hV₂ hd₂
  · rw [hI]
    exact comap_subscheme_morphism_comap_compat (𝟙 T.scheme) ((T.set_boundary L₁).boundary.get ⟨j₁, hj₁⟩)
      (L₂.get ⟨j₂, hj₂⟩) hD I₀
  · exact (comap_preserves_relation (𝟙 T.scheme)
      ((T.set_boundary L₁).boundary.get ⟨j₁, hj₁⟩) (L₂.get ⟨j₂, hj₂⟩) hD
      (List.take (L₁.length - 1) (E₀.eraseIdx j₁))
      (List.take (L₂.length - 1) (w_target.eraseIdx j₂)) hE).symm

theorem relation_preserved_trivial_boundary_case
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hL : tower_induction_hypothesis (fun d => d < n) L O)
    (hbc : resolution_inductive_hypotheses.{u}) (h_approx_cond_2 : inductive_hypothesis_bundle_ideal_sheaf_boundary_tower.{u})
    (T : torsion_data.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_sup_le_sup : torsion_data.equivalent_non_top (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.set_boundary L₁).good_hypotheses)
    (boundary_dim_le_n : (T.set_boundary L₁).dim ≤ n)
    (h_gaussian_2 : (T.set_boundary L₁).multiplicity_bound_torsion_data_pullback_tower)
    (finite_mult_cond : (T.set_boundary L₁).finite_type_multiplicity_condition hV₁.locally_finite_type_13)
    (h_vanishing_nonempty_3 : (ideal_sheaf_vanishing_set (T.set_boundary L₁).ideal (T.set_boundary L₁).mult).Nonempty)
    (hV₂ : (T.set_boundary L₂).good_hypotheses)
    (boundary_dim_le_n_2 : (T.set_boundary L₂).dim ≤ n)
    (h_open_embedding : (T.set_boundary L₂).multiplicity_bound_torsion_data_pullback_tower)
    (h_finite_mult_2 : (T.set_boundary L₂).finite_type_multiplicity_condition hV₂.locally_finite_type_13)
    (h_nonempty_5 : (ideal_sheaf_vanishing_set (T.set_boundary L₂).ideal (T.set_boundary L₂).mult).Nonempty)
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₁) j₁ hj₁ = ⊤) :
    morphism_respects_complexes
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ (ideal_comap_identity (T.set_boundary L₁))
        (boundary_comap_identity (T.set_boundary L₁)) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (ideal_sheaf_data_eq_implies_comap_id_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (boundary_step_default (T.set_boundary L₂) j₂ hj₂)).toblowup_sequence
      (L (boundary_step_default (T.set_boundary L₁) j₁ hj₁)).toblowup_sequence := by
  have h_decay : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₂) j₂ hj₂ = ⊤ := by
    rw [← boundary_lookup_congruence T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact morphism_evaluation_at_points
  have erase_idx_length : (L₁.eraseIdx j₁).length = L₁.length - 1 := by
    simp [List.length_eraseIdx, hj₁]
  have erase_idx_len : (L₂.eraseIdx j₂).length = L₂.length - 1 := by
    simp [List.length_eraseIdx, hj₂]
  have ht₁ : List.take (L₁.length - 1) (L₁.eraseIdx j₁) = L₁.eraseIdx j₁ := by
    rw [← erase_idx_length]; simp
  have ht₂ : List.take (L₂.length - 1) (L₂.eraseIdx j₂) = L₂.eraseIdx j₂ := by
    rw [← erase_idx_len]; simp
  have hI : ideal_comap_identity (T.set_boundary L₂)
      = (ideal_comap_identity (T.set_boundary L₁)).comap (𝟙 T.scheme) :=
    (Scheme.IdealSheafData.comap_id _).symm
  have hE : torsion_data.equivalent_non_top
      (List.take (L₂.length - 1) ((boundary_comap_identity (T.set_boundary L₂)).eraseIdx j₂))
      (List.map (fun D => D.comap (𝟙 T.scheme))
        (List.take (L₁.length - 1) ((boundary_comap_identity (T.set_boundary L₁)).eraseIdx j₁))) := by
    rw [boundary_comap_identity_eq_self (T.set_boundary L₂), boundary_comap_identity_eq_self (T.set_boundary L₁)]
    show torsion_data.equivalent_non_top (List.take (L₂.length - 1) (L₂.eraseIdx j₂))
        (List.map (fun D => D.comap (𝟙 T.scheme)) (List.take (L₁.length - 1) (L₁.eraseIdx j₁)))
    rw [ht₁, ht₂, map_comap_identity_is_self]
    exact h_sup_le_sup
  have main_result_instance_witt_vector_weight_filtration : (boundary_step_default (T.set_boundary L₁) j₁ hj₁).good_hypotheses :=
    second_deriv_bound_2.multiplicity_bound_3 (T.set_boundary L₁) hV₁ h_gaussian_2 finite_mult_cond j₁ hj₁ morphism_evaluation_at_points
  have h_decomp_component : (boundary_step_default (T.set_boundary L₂) j₂ hj₂).good_hypotheses :=
    second_deriv_bound_2.multiplicity_bound_3 (T.set_boundary L₂) hV₂ h_open_embedding h_finite_mult_2 j₂ hj₂ h_decay
  have hda : (boundary_step_default (T.set_boundary L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops (T.set_boundary L₁) hV₁ h_vanishing_nonempty_3 j₁ hj₁
      (ideal_comap_identity (T.set_boundary L₁)) (boundary_comap_identity (T.set_boundary L₁))) boundary_dim_le_n
  have hdb : (boundary_step_default (T.set_boundary L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops (T.set_boundary L₂) hV₂ h_nonempty_5 j₂ hj₂
      (ideal_comap_identity (T.set_boundary L₂)) (boundary_comap_identity (T.set_boundary L₂))) boundary_dim_le_n_2
  exact relation_preserved_under_identity_with_matching_entries hbc h_approx_cond_2 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (ideal_comap_identity (T.set_boundary L₁)) (boundary_comap_identity (T.set_boundary L₁))
    (ideal_comap_identity (T.set_boundary L₂)) (boundary_comap_identity (T.set_boundary L₂))
    hI hE main_result_instance_witt_vector_weight_filtration hda h_decomp_component hdb

theorem relation_preserved_nontrivial_boundary_case
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound_2 : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hL : tower_induction_hypothesis (fun d => d < n) L O)
    (hbc : resolution_inductive_hypotheses.{u}) (h_approx_cond_2 : inductive_hypothesis_bundle_ideal_sheaf_boundary_tower.{u})
    (T : torsion_data.{u}) (L₁ L₂ : List T.scheme.IdealSheafData)
    (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length)
    (heq : L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩)
    (h_sup_le_sup : torsion_data.equivalent_non_top (L₂.eraseIdx j₂) (L₁.eraseIdx j₁))
    (hV₁ : (T.set_boundary L₁).good_hypotheses)
    (boundary_dim_le_n : (T.set_boundary L₁).dim ≤ n)
    (h_gaussian_2 : (T.set_boundary L₁).multiplicity_bound_torsion_data_pullback_tower)
    (finite_mult_cond : (T.set_boundary L₁).finite_type_multiplicity_condition hV₁.locally_finite_type_13)
    (h_vanishing_nonempty_3 : (ideal_sheaf_vanishing_set (T.set_boundary L₁).ideal (T.set_boundary L₁).mult).Nonempty)
    (hV₂ : (T.set_boundary L₂).good_hypotheses)
    (boundary_dim_le_n_2 : (T.set_boundary L₂).dim ≤ n)
    (h_open_embedding : (T.set_boundary L₂).multiplicity_bound_torsion_data_pullback_tower)
    (h_finite_mult_2 : (T.set_boundary L₂).finite_type_multiplicity_condition hV₂.locally_finite_type_13)
    (h_nonempty_5 : (ideal_sheaf_vanishing_set (T.set_boundary L₂).ideal (T.set_boundary L₂).mult).Nonempty)
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₁) j₁ hj₁ ≠ ⊤) :
    morphism_respects_complexes
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_3 (T.set_boundary L₁) j₁ hj₁ (restricted_ideal_at_boundary_j (T.set_boundary L₁) j₁ hj₁)
        (restricted_boundary_at_j (T.set_boundary L₁) j₁ hj₁) T.scheme (𝟙 T.scheme) (L₂.get ⟨j₂, hj₂⟩)
        (ideal_sheaf_data_eq_implies_comap_id_eq L₁ L₂ j₁ j₂ hj₁ hj₂ heq))
      (L (boundary_step_with_provided_data (T.set_boundary L₂) j₂ hj₂)).toblowup_sequence
      (L (boundary_step_with_provided_data (T.set_boundary L₁) j₁ hj₁)).toblowup_sequence := by
  have h_decay : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.set_boundary L₂) j₂ hj₂ ≠ ⊤ := by
    rw [← boundary_lookup_congruence T L₁ L₂ j₁ hj₁ j₂ hj₂ heq]
    exact morphism_evaluation_at_points
  have hI := ideal_sheaf_data_eq_implies_comap_id (h_approx_cond_2.ideal_sheaf_data_index_independence T L₁ L₂ j₁ hj₁ j₂ hj₂ heq)
  have hE := list_rel_preserved_under_comap_id_map (h_approx_cond_2.ideal_sheaf_data_erase_consistency T L₁ L₂ j₁ hj₁ j₂ hj₂ heq h_sup_le_sup)
  have main_result_instance_witt_vector_weight_filtration : (boundary_step_with_provided_data (T.set_boundary L₁) j₁ hj₁).good_hypotheses :=
    second_deriv_bound_2.ih_statement (T.set_boundary L₁) hV₁ h_gaussian_2 finite_mult_cond j₁ hj₁ morphism_evaluation_at_points
  have h_decomp_component : (boundary_step_with_provided_data (T.set_boundary L₂) j₂ hj₂).good_hypotheses :=
    second_deriv_bound_2.ih_statement (T.set_boundary L₂) hV₂ h_open_embedding h_finite_mult_2 j₂ hj₂ h_decay
  have hda : (boundary_step_with_provided_data (T.set_boundary L₁) j₁ hj₁).dim < n :=
    lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops (T.set_boundary L₁) hV₁ h_vanishing_nonempty_3 j₁ hj₁
      (restricted_ideal_at_boundary_j (T.set_boundary L₁) j₁ hj₁)
      (restricted_boundary_at_j (T.set_boundary L₁) j₁ hj₁)) boundary_dim_le_n
  have hdb : (boundary_step_with_provided_data (T.set_boundary L₂) j₂ hj₂).dim < n :=
    lt_of_lt_of_le (second_deriv_bound_2.recursive_step_dim_drops (T.set_boundary L₂) hV₂ h_nonempty_5 j₂ hj₂
      (restricted_ideal_at_boundary_j (T.set_boundary L₂) j₂ hj₂)
      (restricted_boundary_at_j (T.set_boundary L₂) j₂ hj₂)) boundary_dim_le_n_2
  exact relation_preserved_under_identity_with_matching_entries hbc h_approx_cond_2 n L O hL T L₁ L₂ j₁ hj₁ j₂ hj₂ heq
    (restricted_ideal_at_boundary_j (T.set_boundary L₁) j₁ hj₁) (restricted_boundary_at_j (T.set_boundary L₁) j₁ hj₁)
    (restricted_ideal_at_boundary_j (T.set_boundary L₂) j₂ hj₂) (restricted_boundary_at_j (T.set_boundary L₂) j₂ hj₂)
    hI hE main_result_instance_witt_vector_weight_filtration hda h_decomp_component hdb

structure inductive_step_hypothesis_ideal_sheaf_boundary_tower (hres : existence_of_factorization_through_closed_immersion.{u}) (n : ℕ)
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop where
  h_inductive_step :
    ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses) (h_dim_bound_3 : T.dim ≤ n) (h_mult_bound_2 : T.multiplicity_bound_torsion_data_pullback_tower)
      (h_multiplicity_cond : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (L₁ L₂ : List T.scheme.IdealSheafData)
      (j₁ : ℕ) (hj₁ : j₁ < L₁.length) (j₂ : ℕ) (hj₂ : j₂ < L₂.length),
      L₁.get ⟨j₁, hj₁⟩ = L₂.get ⟨j₂, hj₂⟩ →
      torsion_data.equivalent_non_top (L₂.eraseIdx j₂) (L₁.eraseIdx j₁) →
      (T.set_boundary L₁).good_hypotheses → (T.set_boundary L₂).good_hypotheses →
      morphism_respects_complexes (𝟙 T.scheme)
        (((build_resolution_data hres).borel_apply_strict L j₂ (T.set_boundary L₂)).toblowup_sequence)
        (((build_resolution_data hres).borel_apply_strict L j₁ (T.set_boundary L₁)).toblowup_sequence)

theorem dimension_bounded_induction_conclusion (hres : existence_of_factorization_through_closed_immersion.{u}) (n : ℕ)
    (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (h_approx_cond_2 : inductive_step_hypothesis_ideal_sheaf_boundary_tower hres n L) :
    concatenation_compatibility (fun d => d ≤ n) fun j => (build_resolution_data hres).borel_apply_strict L j := by
  refine ⟨?_⟩
  intro T hdim hO hft h_intro_var2 E₁ E₂ E₁' E₂' D h_divisor_bound h_equiv_non_top_3 hV1 hV2
  have take_length_eq : E₁.length < (E₁ ++ D :: E₂).length := by simp
  have h_drop_len : E₁'.length < (E₁' ++ D :: E₂').length := by simp
  have exists_index_x : (E₁' ++ D :: E₂').get ⟨E₁'.length, h_drop_len⟩
      = (E₁ ++ D :: E₂).get ⟨E₁.length, take_length_eq⟩ := by
    rw [list_append_get_head_of_tail, list_append_get_head_of_tail]
  have hbe : torsion_data.equivalent_non_top ((E₁ ++ D :: E₂).eraseIdx E₁.length)
      ((E₁' ++ D :: E₂').eraseIdx E₁'.length) := by
    rw [erase_idx_cons, erase_idx_cons]
    exact h_divisor_bound.equivalent_non_top_append h_equiv_non_top_3
  have log_bound_2 := h_approx_cond_2.h_inductive_step (T.set_boundary (E₁' ++ D :: E₂')) hV2
    hdim hO h_intro_var2 (E₁' ++ D :: E₂') (E₁ ++ D :: E₂) E₁'.length h_drop_len E₁.length take_length_eq
    exists_index_x hbe hV2 hV1
  exact smooth_surjective_implies_relation _ _ log_bound_2

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
