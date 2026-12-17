import Mathlib
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.ideal_sheaf_comap_stalk
import Background.koszul_transition_maps
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.diagram_sequence_construction
import Background.truncation_data_structure
import Background.boundary_pair_structure
import Background.ideal_tower_pullback
import Background.mmp_flip_certificate
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_comap
import Background.ideal_sheaf_validity
import Background.scaled_tower_valuation
import Background.scheme_cech_nerve_base
import Background.diagram_morphism_tower
import Background.blowup_ideal_cochain
import Background.ideal_sheaf_cover_invariants
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.boundary_ideal_tower_data
import Background.ideal_sheaf_local_span
import Background.ideal_sheaf_list_equiv
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem tow_proj_index_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) :
    s.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion i = s.proj i :=
  (s.deformation_data_proj_eq_underlying_proj i).symm

theorem tow_morphism_respects_eq (F : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    {k₁ k₂ : Type u} [Field k₁] [Field k₂] {B Q : Scheme.{u}}
    (pB : B ⟶ Spec (CommRingCat.of k₁)) (bounded_rational_matrix_lie_algebra_height_and_submodule : B.IdealSheafData) (power_bound_formula : ℕ)
    (EB : List B.IdealSheafData) (q : Q ⟶ B)
    (h_morphism_3 scheme_morphism : Q ⟶ Spec (CommRingCat.of k₂)) (h_ideal_sheaf_data_3 ideal_sheaf_data_10 : Q.IdealSheafData) (monotone_bound n_bound : ℕ)
    (ideal_sheaf_list ideal_sheaf_list_2 : List Q.IdealSheafData)
    (hp : h_morphism_3 = scheme_morphism) (hI : h_ideal_sheaf_data_3 = ideal_sheaf_data_10) (hm : monotone_bound = n_bound) (hE : ideal_sheaf_list = ideal_sheaf_list_2)
    (h : stratification_lift q (F (torsion_data.mk k₂ Q h_morphism_3 h_ideal_sheaf_data_3 monotone_bound ideal_sheaf_list)).toblowup_sequence
        (F (torsion_data.mk k₁ B pB bounded_rational_matrix_lie_algebra_height_and_submodule power_bound_formula EB)).toblowup_sequence) :
    stratification_lift q (F (torsion_data.mk k₂ Q scheme_morphism ideal_sheaf_data_10 n_bound ideal_sheaf_list_2)).toblowup_sequence
      (F (torsion_data.mk k₁ B pB bounded_rational_matrix_lie_algebra_height_and_submodule power_bound_formula EB)).toblowup_sequence := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem validity_respects_eq_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] {X : Scheme.{u}}
    (p₁ p₂ : X ⟶ Spec (CommRingCat.of k)) (I₁ I₂ : X.IdealSheafData) (m₁ m₂ : ℕ)
    (E₁ E₂ : List X.IdealSheafData)
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : ideal_sheaf_list_equivalence.valid_triple (torsion_data.mk k X p₁ I₁ m₁ E₁)) :
    ideal_sheaf_list_equivalence.valid_triple (torsion_data.mk k X p₂ I₂ m₂ E₂) := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem scheme_tower.tow_length_preserved {X : Scheme.{u}} (s : blowup_sequence X) :
    (scheme_tower.to_diagram s).to_sphereLike.length = s.length := by
  rw [scheme_tower.to_sphereLike_length]
  rfl

private theorem tow_preserved_ideal_sheaf_smooth_resolution_2 {X : Scheme.{u}} (s : blowup_sequence X) (j : ℕ) :
    (scheme_tower.to_diagram s).to_sphereLike.blowup_sequence_term j = s.blowup_sequence_term j :=
  (scheme_tower.to_sphereLike_obj _ j).trans (scheme_tower.to_diagram_obj s j)

private theorem tow_length_bound_forward {X : Scheme.{u}} (s : blowup_sequence X) {j : ℕ}
    (hj : j ≤ (scheme_tower.to_diagram s).to_sphereLike.length) : j ≤ s.length := by
  rw [scheme_tower.tow_length_preserved] at hj
  exact hj

private theorem tow_length_bound_reverse {X : Scheme.{u}} (s : blowup_sequence X) {j : ℕ}
    (hj : j ≤ s.length) : j ≤ (scheme_tower.to_diagram s).to_sphereLike.length := by
  rw [scheme_tower.tow_length_preserved]
  exact hj

theorem scheme_tower.tow_preserved_ideal_sheaf_smooth_resolution_3 {X : Scheme.{u}} (t : blowup_sequence X) (j : ℕ) :
    (scheme_tower.to_diagram t).to_sphereLike.stratum_inclusion j = t.stratum_inclusion j :=
  (scheme_tower.to_sphereLike_proj (scheme_tower.to_diagram t) j).trans (scheme_tower.shift_proj_eq_original_proj t j)

namespace covering_data_ideal_sheaf_smooth_resolution

variable {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : blowup_sequence X'} {s : blowup_sequence X}

private def tow_morphism_morphism_def (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) (j : ℕ)
    (hj : j ≤ (scheme_tower.to_diagram s').to_sphereLike.length) :
    (scheme_tower.to_diagram s').to_sphereLike.blowup_sequence_term j ⟶ (scheme_tower.to_diagram s).to_sphereLike.blowup_sequence_term (c.idx j) :=
  eqToHom (tow_preserved_ideal_sheaf_smooth_resolution_2 s' j) ≫ c.map j (tow_length_bound_forward s' hj) ≫
    eqToHom (tow_preserved_ideal_sheaf_smooth_resolution_2 s (c.idx j)).symm

private theorem tow_morphism_idx_length (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    c.idx (scheme_tower.to_diagram s').to_sphereLike.length = (scheme_tower.to_diagram s).to_sphereLike.length := by
  rw [scheme_tower.tow_length_preserved s', scheme_tower.tow_length_preserved s]
  exact c.idx_length_eq

private theorem tow_morphism_idx_bounded (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    ∀ j : ℕ, j < (scheme_tower.to_diagram s').to_sphereLike.length →
      c.idx j < (scheme_tower.to_diagram s).to_sphereLike.length := by
  intro j hj
  rw [scheme_tower.tow_length_preserved] at hj
  rw [scheme_tower.tow_length_preserved]
  exact c.idx_lt j hj

private theorem tow_morphism_idx_strictly_increasing (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    ∀ j : ℕ, j < (scheme_tower.to_diagram s').to_sphereLike.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [scheme_tower.tow_length_preserved] at hj
  exact c.idx_strictly_increasing j hj

private theorem tow_morphism_morphism_simplifies (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) (j : ℕ)
    (hj : j ≤ (scheme_tower.to_diagram s').to_sphereLike.length) :
    tow_morphism_morphism_def c j hj = c.map j (tow_length_bound_forward s' hj) := by
  show 𝟙 (s'.blowup_sequence_term j) ≫ c.map j (tow_length_bound_forward s' hj) ≫ 𝟙 (s.blowup_sequence_term (c.idx j))
      = c.map j (tow_length_bound_forward s' hj)
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem is_pullback_of_eq_cech_nerve_flat_lift {A B C D : Scheme.{u}} {f f' : A ⟶ B} {g g' : A ⟶ C}
    {h h' : B ⟶ D} {k k' : C ⟶ D} (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k')
    (H : IsPullback f g h k) : IsPullback f' g' h' k' := by
  subst hf
  subst hg
  subst hh
  subst hk
  exact H

private theorem cover_map_is_pullback (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    ∀ (j : ℕ) (hj : j ≤ (scheme_tower.to_diagram s').to_sphereLike.length),
      IsPullback (tow_morphism_morphism_def c j hj) ((scheme_tower.to_diagram s').to_sphereLike.stratum_inclusion j)
        ((scheme_tower.to_diagram s).to_sphereLike.stratum_inclusion (c.idx j)) φ := by
  intro j hj
  exact is_pullback_of_eq_cech_nerve_flat_lift (tow_morphism_morphism_simplifies c j hj).symm
    (scheme_tower.tow_preserved_ideal_sheaf_smooth_resolution_3 s' j).symm
    (scheme_tower.tow_preserved_ideal_sheaf_smooth_resolution_3 s (c.idx j)).symm rfl
    (c.isPullback j (tow_length_bound_forward s' hj))

private theorem coerce_transition_map_eq {W : Scheme.{u}} (t : blowup_sequence W) {i i' : ℕ}
    (h : i ≤ i') : (scheme_tower.to_diagram t).alg_indep_elim h = t.alg_indep_elim h := by
  induction h with
  | refl =>
      have e1 : (scheme_tower.to_diagram t).alg_indep_elim (le_refl i) = 𝟙 ((scheme_tower.to_diagram t).obj i) := by
        rw [scheme_tower.diagram_morphism_refl_id]
      have e2 : t.alg_indep_elim (le_refl i) = 𝟙 (t.blowup_sequence_term i) := by
        rw [blowup_sequence.iso_zero_at_zero_is_identity]
      exact e1.trans e2.symm
  | @step m hm ih =>
      have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (scheme_tower.to_diagram t).alg_indep_elim (Nat.le_succ m) = t.blowup_sequence_step m :=
        (scheme_tower.diagram_morphism_succ_eq_map (scheme_tower.to_diagram t) m).trans (scheme_tower.shift_map_eq_original_map t m)
      have h1 : (scheme_tower.to_diagram t).alg_indep_elim (Nat.le_trans hm (Nat.le_succ m))
          = (scheme_tower.to_diagram t).alg_indep_elim (Nat.le_succ m) ≫ (scheme_tower.to_diagram t).alg_indep_elim hm :=
        (scheme_tower.diagram_morphism_comp (scheme_tower.to_diagram t) hm (Nat.le_succ m)).symm
      have h_abs_bound_3 : (scheme_tower.to_diagram t).alg_indep_elim (Nat.le_succ m) ≫ (scheme_tower.to_diagram t).alg_indep_elim hm
          = t.blowup_sequence_step m ≫ (scheme_tower.to_diagram t).alg_indep_elim hm :=
        congrArg (fun f : t.blowup_sequence_term (m + 1) ⟶ t.blowup_sequence_term m => f ≫ (scheme_tower.to_diagram t).alg_indep_elim hm) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
      have h2b : t.blowup_sequence_step m ≫ (scheme_tower.to_diagram t).alg_indep_elim hm
          = t.blowup_sequence_step m ≫ t.alg_indep_elim hm :=
        congrArg (fun g : t.blowup_sequence_term m ⟶ t.blowup_sequence_term i => t.blowup_sequence_step m ≫ g) ih
      have h3 : t.blowup_sequence_step m ≫ t.alg_indep_elim hm = t.alg_indep_elim (Nat.le_trans hm (Nat.le_succ m)) := by
        rw [blowup_sequence.cosimplicial_object_succ_transition]
        exact blowup_sequence.cosimplicial_object_transition_compose t hm (Nat.le_succ m)
      exact h1.trans (h_abs_bound_3.trans (h2b.trans h3))

private theorem coerce_cover_transition_map_eq {W : Scheme.{u}} (t : blowup_sequence W) {i i' : ℕ}
    (h : i ≤ i') : (scheme_tower.to_diagram t).to_sphereLike.alg_indep_elim h = t.alg_indep_elim h :=
  (scheme_tower.diagram_morphism_eq_underlying (scheme_tower.to_diagram t) h).trans (coerce_transition_map_eq t h)

private theorem coerce_cover_vertex_eq {W : Scheme.{u}} (t : blowup_sequence W) (i : ℕ) :
    (scheme_tower.to_diagram t).to_sphereLike.blowup_sequence_step i = t.blowup_sequence_step i :=
  (blowup_sequence.cosimplicial_object_succ_transition ((scheme_tower.to_diagram t).to_sphereLike) i).trans
    ((coerce_cover_transition_map_eq t (Nat.le_succ i)).trans
      (blowup_sequence.cosimplicial_object_succ_transition t i).symm)

private theorem cover_step_commutes (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    ∀ (j : ℕ) (hj : j < (scheme_tower.to_diagram s').to_sphereLike.length),
      (scheme_tower.to_diagram s').to_sphereLike.blowup_sequence_step j ≫ tow_morphism_morphism_def c j (le_of_lt hj) =
        tow_morphism_morphism_def c (j + 1) hj ≫
          (scheme_tower.to_diagram s).to_sphereLike.alg_indep_elim (le_of_lt (tow_morphism_idx_strictly_increasing c j hj)) := by
  intro j hj
  have hlt : j < s'.length := by
    have h := hj
    rw [scheme_tower.tow_length_preserved] at h
    exact h
  rw [tow_morphism_morphism_simplifies c j (le_of_lt hj), tow_morphism_morphism_simplifies c (j + 1) hj,
    coerce_cover_vertex_eq, coerce_cover_transition_map_eq]
  exact c.step j hlt

private theorem eq_to_hom_chain_collapse_simple {A B : Scheme.{u}} (hA : A = A) (hB : B = B)
    (f : A ⟶ B) : eqToHom hA ≫ f ≫ eqToHom hB = f := by
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem cover_center_comap (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    ∀ (j : ℕ) (hj : j < (scheme_tower.to_diagram s').to_sphereLike.length),
      (scheme_tower.to_diagram s').to_sphereLike.center j =
        ((scheme_tower.to_diagram s).to_sphereLike.center (c.idx j)).comap (tow_morphism_morphism_def c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (scheme_tower.tow_length_preserved s'))
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : tow_morphism_morphism_def c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    eq_to_hom_chain_collapse_simple (tow_preserved_ideal_sheaf_smooth_resolution_2 s' j) (tow_preserved_ideal_sheaf_smooth_resolution_2 s (c.idx j)).symm
      (c.map j (tow_length_bound_forward s' (le_of_lt hj)))
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  exact c.h_comap_eq_center j hj'

private theorem cover_center_ne_top (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    ∀ j : ℕ, j < (scheme_tower.to_diagram s').to_sphereLike.length →
      (scheme_tower.to_diagram s').to_sphereLike.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < s'.length := lt_of_lt_of_le hj (le_of_eq (scheme_tower.tow_length_preserved s'))
  exact c.boundary_centers_not_top j hj'

private theorem cover_omitted_support_disjoint (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    ∀ i : ℕ, i < (scheme_tower.to_diagram s).to_sphereLike.length →
      (∀ j : ℕ, j < (scheme_tower.to_diagram s').to_sphereLike.length → c.idx j ≠ i) →
      ∀ z : ↥((scheme_tower.to_diagram s).to_sphereLike.blowup_sequence_term i),
        z ∈ ((scheme_tower.to_diagram s).to_sphereLike.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((scheme_tower.to_diagram s).to_sphereLike.stratum_inclusion i).base z := by
  intro i hi h_ultrafilter_empty z hz x'
  have hi' : i < s.length := by
    rw [scheme_tower.tow_length_preserved] at hi
    exact hi
  have idx_neq : ∀ j : ℕ, j < s'.length → c.idx j ≠ i := by
    intro j hj
    refine h_ultrafilter_empty j ?_
    rw [scheme_tower.tow_length_preserved]
    exact hj
  have h := c.omitted i hi' idx_neq z hz x'
  rw [scheme_tower.tow_preserved_ideal_sheaf_smooth_resolution_3 s i]
  exact h

def tomatrix_step_function_data_structure (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike where
  idx := c.idx
  map := tow_morphism_morphism_def c
  idx_length_eq := tow_morphism_idx_length c
  idx_lt := tow_morphism_idx_bounded c
  idx_strictly_increasing := tow_morphism_idx_strictly_increasing c
  isPullback := cover_map_is_pullback c
  step := cover_step_commutes c
  h_comap_eq_center := cover_center_comap c
  boundary_centers_not_top := cover_center_ne_top c
  omitted := cover_omitted_support_disjoint c

private def cover_map_via_eq_to_hom
    (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike)
    (j : ℕ) (hj : j ≤ s'.length) : s'.blowup_sequence_term j ⟶ s.blowup_sequence_term (c.idx j) :=
  eqToHom (tow_preserved_ideal_sheaf_smooth_resolution_2 s' j).symm ≫ c.map j (tow_length_bound_reverse s' hj) ≫
    eqToHom (tow_preserved_ideal_sheaf_smooth_resolution_2 s (c.idx j))

private theorem cover_idx_length_eq
    (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike) :
    c.idx s'.length = s.length := by
  have h := c.idx_length_eq
  rw [scheme_tower.tow_length_preserved s', scheme_tower.tow_length_preserved s] at h
  exact h

private theorem cover_idx_bounded
    (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike) :
    ∀ j : ℕ, j < s'.length → c.idx j < s.length := by
  intro j hj
  have hj' : j < (scheme_tower.to_diagram s').to_sphereLike.length := by
    rw [scheme_tower.tow_length_preserved]
    exact hj
  have h := c.idx_lt j hj'
  rw [scheme_tower.tow_length_preserved] at h
  exact h

private theorem cover_idx_strictly_monotone
    (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike) :
    ∀ j : ℕ, j < s'.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  refine c.idx_strictly_increasing j ?_
  rw [scheme_tower.tow_length_preserved]
  exact hj

private theorem cover_map_via_eq_to_hom_eq
    (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike)
    (j : ℕ) (hj : j ≤ s'.length) :
    cover_map_via_eq_to_hom c j hj = c.map j (tow_length_bound_reverse s' hj) :=
  eq_to_hom_chain_collapse_simple (tow_preserved_ideal_sheaf_smooth_resolution_2 s' j).symm (tow_preserved_ideal_sheaf_smooth_resolution_2 s (c.idx j))
    (c.map j (tow_length_bound_reverse s' hj))

private theorem covering_map_is_pullback
    (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike) :
    ∀ (j : ℕ) (hj : j ≤ s'.length),
      IsPullback (cover_map_via_eq_to_hom c j hj) (s'.stratum_inclusion j) (s.stratum_inclusion (c.idx j)) φ := by
  intro j hj
  exact is_pullback_of_eq_cech_nerve_flat_lift (cover_map_via_eq_to_hom_eq c j hj).symm (scheme_tower.tow_preserved_ideal_sheaf_smooth_resolution_3 s' j)
    (scheme_tower.tow_preserved_ideal_sheaf_smooth_resolution_3 s (c.idx j)) rfl
    (c.isPullback j (tow_length_bound_reverse s' hj))

private theorem covering_map_step_commutes
    (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.blowup_sequence_step j ≫ cover_map_via_eq_to_hom c j (le_of_lt hj) =
        cover_map_via_eq_to_hom c (j + 1) hj ≫ s.alg_indep_elim (le_of_lt (cover_idx_strictly_monotone c j hj)) := by
  intro j hj
  have hj' : j < (scheme_tower.to_diagram s').to_sphereLike.length := by
    rw [scheme_tower.tow_length_preserved]
    exact hj
  have key := c.step j hj'
  rw [coerce_cover_vertex_eq, coerce_cover_transition_map_eq] at key
  rw [cover_map_via_eq_to_hom_eq c j (le_of_lt hj), cover_map_via_eq_to_hom_eq c (j + 1) hj]
  exact key

private theorem covering_map_center_comap
    (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike) :
    ∀ (j : ℕ) (hj : j < s'.length),
      s'.center j = (s.center (c.idx j)).comap (cover_map_via_eq_to_hom c j (le_of_lt hj)) := by
  intro j hj
  have hj' : j < (scheme_tower.to_diagram s').to_sphereLike.length := by
    rw [scheme_tower.tow_length_preserved]
    exact hj
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : cover_map_via_eq_to_hom c j (le_of_lt hj) = c.map j (le_of_lt hj') :=
    eq_to_hom_chain_collapse_simple (tow_preserved_ideal_sheaf_smooth_resolution_2 s' j).symm (tow_preserved_ideal_sheaf_smooth_resolution_2 s (c.idx j))
      (c.map j (tow_length_bound_reverse s' (le_of_lt hj)))
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  exact c.h_comap_eq_center j hj'

private theorem covering_map_center_ne_top
    (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike) :
    ∀ j : ℕ, j < s'.length → s'.center j ≠ ⊤ := by
  intro j hj
  have hj' : j < (scheme_tower.to_diagram s').to_sphereLike.length := by
    rw [scheme_tower.tow_length_preserved]
    exact hj
  exact c.boundary_centers_not_top j hj'

private theorem covering_map_omitted_support
    (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.length → c.idx j ≠ i) →
      ∀ z : ↥(s.blowup_sequence_term i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.stratum_inclusion i).base z := by
  intro i hi h_ultrafilter_empty z hz x'
  have hi' : i < (scheme_tower.to_diagram s).to_sphereLike.length := by
    rw [scheme_tower.tow_length_preserved]
    exact hi
  have idx_neq : ∀ j : ℕ, j < (scheme_tower.to_diagram s').to_sphereLike.length → c.idx j ≠ i := by
    intro j hj
    refine h_ultrafilter_empty j ?_
    rw [scheme_tower.tow_length_preserved] at hj
    exact hj
  have h := c.omitted i hi' idx_neq z hz x'
  rw [scheme_tower.tow_preserved_ideal_sheaf_smooth_resolution_3 s i] at h
  exact h

def mk_covering_map (c : covering_data_ideal_sheaf_smooth_resolution φ (scheme_tower.to_diagram s').to_sphereLike (scheme_tower.to_diagram s).to_sphereLike) :
    covering_data_ideal_sheaf_smooth_resolution φ s' s where
  idx := c.idx
  map := cover_map_via_eq_to_hom c
  idx_length_eq := cover_idx_length_eq c
  idx_lt := cover_idx_bounded c
  idx_strictly_increasing := cover_idx_strictly_monotone c
  isPullback := covering_map_is_pullback c
  step := covering_map_step_commutes c
  h_comap_eq_center := covering_map_center_comap c
  boundary_centers_not_top := covering_map_center_ne_top c
  omitted := covering_map_omitted_support c

end covering_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution

end
