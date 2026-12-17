import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support_2
import Background.ideal_sheaf_comap_support
import Background.flat_ideal_sheaf_pullback
import Background.ideal_sheaf_operations
import Background.saturation_ideal_localization
import Background.koszul_transition_maps
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.diagram_sequence_construction
import Background.diagram_morphism_tower
import Background.ideal_sheaf_list_equiv
import Background.scheme_tower_projection
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem ideal_list_append_top_equivalence {X : Scheme.{u}} (L : List X.IdealSheafData) :
    torsion_data.equivalent_non_top (L ++ [⊤]) L := by
  rw [torsion_data.equivalent_non_top_iff]
  induction L with
  | nil => simp [torsion_data.filter_non_top]
  | cons D t ih =>
      simp only [torsion_data.filter_non_top, List.cons_append, List.filter_cons] at ih ⊢
      rw [ih]

private theorem eq_subst_ideal_sheaf_smooth_resolution {X : Scheme.{u}} {A B C : List X.IdealSheafData}
    (h : torsion_data.equivalent_non_top A B) (e : C = B) : torsion_data.equivalent_non_top A C := by
  subst e
  exact h

private theorem top_ideal_power_mul_id {X : Scheme.{u}} (J : X.IdealSheafData) (m : ℕ) :
    (⊤ : X.IdealSheafData) ^ m * J = J := by
  have e : (1 : X.IdealSheafData) = ⊤ := rfl
  rw [← e, one_pow, one_mul]

private theorem ideal_comap_eq_to_hom_compat {F : ℕ → Scheme.{u}} (G : ∀ n, (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).comap (f ≫ eqToHom (congrArg F h)) = (G a).comap f := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e, Category.comp_id]

private theorem ideal_list_map_eq_of_index_eq {F : ℕ → Scheme.{u}} (G : ∀ n, List (F n).IdealSheafData)
    {a b : ℕ} (h : a = b) {W : Scheme.{u}} (f : W ⟶ F a) :
    (G b).map (fun D => D.comap (f ≫ eqToHom (congrArg F h)))
      = (G a).map (fun D => D.comap f) := by
  cases h
  have e : (eqToHom (congrArg F (rfl : a = a)) : F a ⟶ F a) = 𝟙 (F a) := rfl
  rw [e]
  simp

private theorem blowup_algebraic_space_step_ideal_pullback {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (n : ℕ) (hn : n < s.length)
    {W : Scheme.{u}} (f : W ⟶ s.obj (n + 1))
    (h_noetherian_adjoin : AlgebraicGeometry.IsNoetherian (s.obj (n + 1)))
    (hf : (s.center n).comap (f ≫ s.map n) = ⊤) :
    (s.ideal n).comap (f ≫ s.map n) = (s.ideal (n + 1)).comap f ∧
      torsion_data.equivalent_non_top ((s.boundary (n + 1)).map (fun D => D.comap f))
        ((s.boundary n).map (fun D => D.comap (f ≫ s.map n))) := by
  have := h_noetherian_adjoin
  have he : ((s.center n).comap (s.map n)).comap f = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact hf
  have hST : ∀ D : (s.obj n).IdealSheafData,
      (ideal_sheaf_data_ker_of_morphism (s.map n) (s.center n) D).comap f = D.comap (f ≫ s.map n) := by
    intro D
    rw [ideal_sheaf_data_comap_eq_when_support_trivial (s.map n) (s.center n) D f he,
      ← Scheme.IdealSheafData.comap_comp]
  constructor
  · have h1 := s.tower_index_bound n hn
    simp only [ideal_sheaf_data_comap_eq] at h1
    have h2 := congrArg (fun J : (s.obj (n + 1)).IdealSheafData => J.comap f) h1
    rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow, he,
      top_ideal_power_mul_id] at h2
    simpa [Scheme.IdealSheafData.comap_comp] using h2.symm
  · have h_sum_elim_eq : ((fun D : (s.obj (n + 1)).IdealSheafData => D.comap f) ∘
        ideal_sheaf_data_ker_of_morphism (s.map n) (s.center n))
        = fun D => D.comap (f ≫ s.map n) := by
      funext D
      exact hST D
    rw [s.h_tower n hn, List.map_append, List.map_map, List.map_cons, List.map_nil,
      ideal_sheaf_data_comap_eq, he, h_sum_elim_eq]
    exact ideal_list_append_top_equivalence _

namespace covering_data_ideal_sheaf_smooth_resolution

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

def cochain_morphism_arrow {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.blowup_sequence_term j ⟶ s.blowup_sequence_term i :=
  c.map j hj ≫ s.val_tendsto_inf hi

theorem cochain_arrow_def_unfold {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.cochain_morphism_arrow j hj i hi = c.map j hj ≫ s.val_tendsto_inf hi := rfl

theorem cochain_arrow_at_idx_eq_map {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) :
    c.cochain_morphism_arrow j hj (c.idx j) le_rfl = c.map j hj := by
  rw [cochain_arrow_def_unfold, blowup_sequence.iso_zero_at_zero_is_identity, Category.comp_id]

theorem cochain_arrow_succ_factorization {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j) :
    c.cochain_morphism_arrow j hj i (le_of_lt hi) = c.cochain_morphism_arrow j hj (i + 1) hi ≫ s.blowup_sequence_step i := by
  simp only [cochain_arrow_def_unfold, blowup_sequence.cosimplicial_object_succ_transition, Category.assoc, blowup_sequence.cosimplicial_object_transition_compose]

theorem cochain_arrow_commutes_with_structure {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    c.cochain_morphism_arrow j hj i hi ≫ s.stratum_inclusion i = s'.stratum_inclusion j ≫ φ := by
  rw [cochain_arrow_def_unfold, Category.assoc, blowup_sequence.stratum_inclusion_compat]
  exact (c.isPullback j hj).w

private theorem cochain_idx_monotone {s' : blowup_sequence X'} {s : blowup_sequence X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) :
    ∀ b : ℕ, b ≤ s'.length → ∀ a : ℕ, a ≤ b → c.idx a ≤ c.idx b := by
  intro b
  induction b with
  | zero =>
      intro _ a ha
      rw [Nat.le_zero.1 ha]
  | succ n ih =>
      intro hb a ha
      rcases Nat.lt_or_ge a (n + 1) with h | h
      · exact le_trans (ih (Nat.le_of_succ_le hb) a (Nat.lt_succ_iff.1 h))
          (le_of_lt (c.idx_strictly_increasing n hb))
      · have hae : a = n + 1 := le_antisymm ha h
        subst hae
        exact le_rfl

theorem cochain_idx_bounded_by_length {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) : c.idx j ≤ s.length := by
  rcases Nat.lt_or_ge j s'.length with h | h
  · exact le_of_lt (c.idx_lt j h)
  · have poly_subst_rename : j = s'.length := le_antisymm hj h
    subst poly_subst_rename
    exact le_of_eq c.idx_length_eq

theorem cochain_center_comap_top {s' : blowup_sequence X'} {s : blowup_sequence X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i < c.idx j)
    (h_ultrafilter_empty : ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i) :
    (s.center i).comap (c.cochain_morphism_arrow j hj i (le_of_lt hi)) = ⊤ := by
  have hilt : i < s.length := lt_of_lt_of_le hi (c.cochain_idx_bounded_by_length j hj)
  have hw : c.cochain_morphism_arrow j hj i (le_of_lt hi) ≫ s.stratum_inclusion i = s'.stratum_inclusion j ≫ φ :=
    c.cochain_arrow_commutes_with_structure j hj i (le_of_lt hi)
  rw [Scheme.IdealSheafData.eq_top_iff_support_empty]
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  refine c.omitted i hilt h_ultrafilter_empty _ hy ((s'.stratum_inclusion j).base y) ?_
  have hb : (c.cochain_morphism_arrow j hj i (le_of_lt hi) ≫ s.stratum_inclusion i).base y
      = (s'.stratum_inclusion j ≫ φ).base y := by rw [hw]
  simpa using hb.symm

theorem cochain_idx_unique_between {s' : blowup_sequence X'} {s : blowup_sequence X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) (j : ℕ) (hj : j + 1 ≤ s'.length) (i : ℕ)
    (hlo : c.idx j < i) (hhi : i < c.idx (j + 1)) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' q_exists
  rcases Nat.lt_or_ge j' (j + 1) with h | h
  · have hm := cochain_idx_monotone c j (Nat.le_of_succ_le hj) j' (Nat.lt_succ_iff.1 h)
    omega
  · have hm := cochain_idx_monotone c j' (le_of_lt hj') (j + 1) h
    omega

theorem cochain_idx_below_zero_unique {s' : blowup_sequence X'} {s : blowup_sequence X}
    (c : covering_data_ideal_sheaf_smooth_resolution φ s' s) (i : ℕ) (hi : i < c.idx 0) :
    ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ i := by
  intro j' hj' q_exists
  have hm := cochain_idx_monotone c j' (le_of_lt hj') 0 (Nat.zero_le _)
  omega

theorem flat_map_compat {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Flat (c.map j hj) := by
  have h : MorphismProperty.IsStableUnderBaseChange (@AlgebraicGeometry.Flat) := inferInstance
  exact h.of_isPullback (c.isPullback j hj).flip inferInstance

theorem cochain_pullback_square {s' : blowup_sequence X'} {s : blowup_sequence X} (c : covering_data_ideal_sheaf_smooth_resolution φ s' s)
    [AlgebraicGeometry.Flat φ] (j : ℕ) (hj : j < s'.length) :
    IsPullback (c.cochain_morphism_arrow (j + 1) hj (c.idx j + 1) (c.idx_strictly_increasing j hj))
      (s'.blowup_sequence_step j) (s.blowup_sequence_step (c.idx j)) (c.map j (le_of_lt hj)) := by
  have idx_lt_length : c.idx j < s.length := c.idx_lt j hj
  have hbl : normalized_blowup (s.blowup_sequence_step (c.idx j)) (s.center (c.idx j)) :=
    s.cosimplicial_object_succ_center_commutative _ idx_lt_length
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.flat_map_compat j (le_of_lt hj)
  have hbj : normalized_blowup (s'.blowup_sequence_step j) (s'.center j) := s'.cosimplicial_object_succ_center_commutative j hj
  have h_normalized_blowup_2 : normalized_blowup (s'.blowup_sequence_step j) ((s.center (c.idx j)).comap (c.map j (le_of_lt hj))) := by
    rw [← c.h_comap_eq_center j hj]
    exact hbj
  obtain ⟨q, hq, hsq⟩ := hbl.flat_pullback_factorization (c.map j (le_of_lt hj)) h_normalized_blowup_2
  have h_locally_principal_3 : locally_principal_ideal ((s'.center j).comap (s'.blowup_sequence_step j)) := by
    unfold ideal_sheaf_smooth_resolution.normalized_blowup at hbj
    exact hbj.1
  have h_locally_principal_4 : locally_principal_ideal
      ((s.center (c.idx j)).comap (s'.blowup_sequence_step j ≫ c.map j (le_of_lt hj))) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, ← c.h_comap_eq_center j hj]
    exact h_locally_principal_3
  have reduce_polynomial_identity_to_S : c.cochain_morphism_arrow (j + 1) hj (c.idx j + 1) (c.idx_strictly_increasing j hj) ≫ s.blowup_sequence_step (c.idx j)
      = s'.blowup_sequence_step j ≫ c.map j (le_of_lt hj) := by
    rw [← c.cochain_arrow_succ_factorization (j + 1) hj (c.idx j) (c.idx_strictly_increasing j hj), cochain_arrow_def_unfold]
    exact (c.step j hj).symm
  have heq : c.cochain_morphism_arrow (j + 1) hj (c.idx j + 1) (c.idx_strictly_increasing j hj) = q :=
    hbl.hom_ext_gen h_locally_principal_4 reduce_polynomial_identity_to_S hq
  rw [heq]
  exact hsq

private def blowup_seq_morphism_obj_arrow {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (s' : deformation_data_ideal_sheaf_smooth_resolution q I' m E')
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.obj j ⟶ s.obj i :=
  c.cochain_morphism_arrow j hj i hi

private def blowup_seq_morphism_map {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (s' : deformation_data_ideal_sheaf_smooth_resolution q I' m E')
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (j : ℕ) (hj : j ≤ s'.length) : s'.obj j ⟶ s.obj (c.idx j) :=
  c.map j hj

private theorem proj_compatibility_with_morphism {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (s' : deformation_data_ideal_sheaf_smooth_resolution q I' m E')
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) :
    blowup_seq_morphism_obj_arrow s s' c j hj i hi ≫ s.proj i = s'.proj j ≫ g := by
  have h := c.cochain_arrow_commutes_with_structure j hj i hi
  rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_proj_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_proj_eq] at h
  exact h

private theorem proj_at_idx_eq_full_map {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (s' : deformation_data_ideal_sheaf_smooth_resolution q I' m E')
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (j : ℕ) (hj : j ≤ s'.length) :
    blowup_seq_morphism_obj_arrow s s' c j hj (c.idx j) le_rfl = blowup_seq_morphism_map s s' c j hj :=
  c.cochain_arrow_at_idx_eq_map j hj

theorem flat_stratification_ideal_boundary_transfer {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
    {g : Y ⟶ X} [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (s' : deformation_data_ideal_sheaf_smooth_resolution q I' m E')
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (hI : I' = I.comap g)
    (hE : torsion_data.equivalent_non_top E' (E.map (fun D => D.comap g)))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion ∧
      torsion_data.equivalent_non_top (s'.boundary s'.length)
        ((s.boundary s.length).map (fun D => D.comap c.top_stratum_inclusion)) := by
  subst hI
  have h_defect_zero : ∀ (j : ℕ) (hj : j ≤ s'.length) (b : ℕ) (hb : b ≤ c.idx j) (a : ℕ) (hab : a ≤ b),
      (∀ t : ℕ, a ≤ t → t < b → ∀ j' : ℕ, j' < s'.length → c.idx j' ≠ t) →
        (s.ideal a).comap (blowup_seq_morphism_obj_arrow s s' c j hj a (le_trans hab hb)) =
            (s.ideal b).comap (blowup_seq_morphism_obj_arrow s s' c j hj b hb) ∧
          torsion_data.equivalent_non_top
            ((s.boundary a).map (fun D => D.comap (blowup_seq_morphism_obj_arrow s s' c j hj a (le_trans hab hb))))
            ((s.boundary b).map (fun D => D.comap (blowup_seq_morphism_obj_arrow s s' c j hj b hb))) := by
    intro j hj b
    induction b with
    | zero =>
        intro hb a hab _
        have ha0 : a = 0 := Nat.le_zero.1 hab
        subst ha0
        exact ⟨rfl, torsion_data.equivalent_non_top.Le_refl _⟩
    | succ nn ihb =>
        intro hb a hab h_product_bound_4
        rcases Nat.lt_or_ge a (nn + 1) with h | h
        · have han : a ≤ nn := Nat.lt_succ_iff.1 h
          have hnb : nn ≤ c.idx j := le_trans (Nat.le_succ nn) hb
          obtain ⟨choice_I2_lower_bound, box_power⟩ := ihb hnb a han (fun t ht algebraic_integral_closure_valuation_characterization => h_product_bound_4 t ht (Nat.lt_succ_of_lt algebraic_integral_closure_valuation_characterization))
          have hnlt : nn < c.idx j := lt_of_lt_of_le (Nat.lt_succ_self nn) hb
          have hlen : c.idx j ≤ s.length := c.cochain_idx_bounded_by_length j hj
          have h_nn_lt_len : nn < s.length := lt_of_lt_of_le hnlt hlen
          have h_boundary_centers : (s.center nn).comap (blowup_seq_morphism_obj_arrow s s' c j hj nn hnb) = ⊤ := by
            have h0 := c.cochain_center_comap_top j hj nn hnlt (h_product_bound_4 nn han (Nat.lt_succ_self nn))
            rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq] at h0
            exact h0
          have hmt : blowup_seq_morphism_obj_arrow s s' c j hj nn hnb
              = blowup_seq_morphism_obj_arrow s s' c j hj (nn + 1) hb ≫ s.map nn := by
            have h0 := c.cochain_arrow_succ_factorization j hj nn hnlt
            rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq] at h0
            exact h0
          have h_preimage_top_2 : (s.center nn).comap
              (blowup_seq_morphism_obj_arrow s s' c j hj (nn + 1) hb ≫ s.map nn) = ⊤ := by
            rw [← hmt]
            exact h_boundary_centers
          obtain ⟨choice_alpha_exponential_bound, box_scalar_multiple⟩ := blowup_algebraic_space_step_ideal_pullback s nn h_nn_lt_len (blowup_seq_morphism_obj_arrow s s' c j hj (nn + 1) hb)
            (hN (nn + 1) h_nn_lt_len) h_preimage_top_2
          constructor
          · refine choice_I2_lower_bound.trans ?_
            rw [hmt]
            exact choice_alpha_exponential_bound
          · refine box_power.trans ?_
            rw [hmt]
            exact box_scalar_multiple.symm
        · have hae : a = nn + 1 := le_antisymm hab h
          subst hae
          exact ⟨rfl, torsion_data.equivalent_non_top.Le_refl _⟩
  have main : ∀ (j : ℕ) (hj : j ≤ s'.length),
      s'.ideal j = (s.ideal (c.idx j)).comap (blowup_seq_morphism_map s s' c j hj) ∧
        torsion_data.equivalent_non_top (s'.boundary j)
          ((s.boundary (c.idx j)).map (fun D => D.comap (blowup_seq_morphism_map s s' c j hj))) := by
    intro j
    induction j with
    | zero =>
        intro hj0
        have hz : (0 : ℕ) ≤ c.idx 0 := Nat.zero_le _
        obtain ⟨r1, r2⟩ := h_defect_zero 0 hj0 (c.idx 0) le_rfl 0 hz
          (fun t _ ht => c.cochain_idx_below_zero_unique t ht)
        have hmi : blowup_seq_morphism_obj_arrow s s' c 0 hj0 (c.idx 0) le_rfl = blowup_seq_morphism_map s s' c 0 hj0 :=
          proj_at_idx_eq_full_map s s' c 0 hj0
        have e1 : s'.ideal 0 = (s.ideal 0).comap (blowup_seq_morphism_obj_arrow s s' c 0 hj0 0 hz) := by
          rw [s'.derivation_closed_ideal_is_zero, s.derivation_closed_ideal_is_zero, ← s.proj_zero, ← s'.proj_zero,
            ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
            proj_compatibility_with_morphism]
        constructor
        · refine e1.trans ?_
          rw [← hmi]
          exact r1
        · have height_invariance_under_field_embedding : torsion_data.equivalent_non_top
              (E'.map (fun D => D.comap (s'.proj 0)))
              ((E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))) :=
            torsion_data.equivalent_non_top.map _ (by simp) hE
          have hlist : (E.map (fun D => D.comap g)).map (fun D => D.comap (s'.proj 0))
              = (E.map (fun D => D.comap (s.proj 0))).map
                (fun D => D.comap (blowup_seq_morphism_obj_arrow s s' c 0 hj0 0 hz)) := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro D _
            simp only [Function.comp_apply]
            rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
              proj_compatibility_with_morphism]
          have corollary_Q : s'.boundary 0 = E'.map (fun D => D.comap (s'.proj 0)) := by
            rw [s'.boundary_zero, ← s'.proj_zero]
          have h_boundary_comap_2 : s.boundary 0 = E.map (fun D => D.comap (s.proj 0)) := by
            rw [s.boundary_zero, ← s.proj_zero]
          rw [corollary_Q]
          refine height_invariance_under_field_embedding.trans ?_
          rw [hlist, ← h_boundary_comap_2, ← hmi]
          exact r2
    | succ n ih =>
        intro hj
        have hn : n < s'.length := hj
        have hnle : n ≤ s'.length := le_of_lt hn
        obtain ⟨h_inductive_2, sub_equiv_mapped⟩ := ih hnle
        have idx_lt_length : c.idx n < s.length := c.idx_lt n hn
        have second_component_3 : c.idx n < c.idx (n + 1) := c.idx_strictly_increasing n hn
        have center_eq_comap_3 : s'.center n = (s.center (c.idx n)).comap (blowup_seq_morphism_map s s' c n hnle) := by
          have h0 := c.h_comap_eq_center n hn
          rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq] at h0
          exact h0
        have hsq : IsPullback (blowup_seq_morphism_obj_arrow s s' c (n + 1) hj (c.idx n + 1) second_component_3) (s'.map n)
            (s.map (c.idx n)) (blowup_seq_morphism_map s s' c n hnle) := by
          have h0 := c.cochain_pullback_square n hn
          rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_map_eq] at h0
          exact h0
        have hw := hsq.w
        have h_extra_42 : (s'.center n).comap (s'.map n)
            = ((s.center (c.idx n)).comap (s.map (c.idx n))).comap
              (blowup_seq_morphism_obj_arrow s s' c (n + 1) hj (c.idx n + 1) second_component_3) := by
          rw [center_eq_comap_3, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hw]
        have blowup_down : normalized_blowup (s.map (c.idx n)) (s.center (c.idx n)) := s.blowup_map _ idx_lt_length
        have hb' : normalized_blowup (s'.map n) (s'.center n) := s'.blowup_map n hn
        have h_locally_principal_4 : locally_principal_ideal ((s'.center n).comap (s'.map n)) := by
          unfold ideal_sheaf_smooth_resolution.normalized_blowup at hb'
          exact hb'.1
        have ideal_succ_mem : s'.ideal (n + 1)
            = (s.ideal (c.idx n + 1)).comap
              (blowup_seq_morphism_obj_arrow s s' c (n + 1) hj (c.idx n + 1) second_component_3) := by
          refine (h_locally_principal_4.pow m).ideal_sheaf_mul_cancellation_eq ?_
          have h1 := s'.tower_index_bound n hn
          have h2 := s.tower_index_bound (c.idx n) idx_lt_length
          simp only [ideal_sheaf_data_comap_eq] at h1 h2
          rw [h1, h_inductive_2, ← Scheme.IdealSheafData.comap_comp, ← hw,
            Scheme.IdealSheafData.comap_comp, ← h2, Scheme.IdealSheafData.comap_mul,
            Scheme.IdealSheafData.comap_pow, ← h_extra_42]
        have : AlgebraicGeometry.Flat (blowup_seq_morphism_map s s' c n hnle) := c.flat_map_compat n hnle
        have := hN (c.idx n + 1) idx_lt_length
        have := hN' (n + 1) hj
        have hST : ∀ D : (s.obj (c.idx n)).IdealSheafData,
            (ideal_sheaf_data_ker_of_morphism (s.map (c.idx n)) (s.center (c.idx n)) D).comap
                (blowup_seq_morphism_obj_arrow s s' c (n + 1) hj (c.idx n + 1) second_component_3)
              = ideal_sheaf_data_ker_of_morphism (s'.map n) (s'.center n) (D.comap (blowup_seq_morphism_map s s' c n hnle)) := by
          intro D
          rw [blowup_comap_flat_pullback_noetherian (s.map (c.idx n))
            (blowup_seq_morphism_map s s' c n hnle) (s'.map n)
            (blowup_seq_morphism_obj_arrow s s' c (n + 1) hj (c.idx n + 1) second_component_3) hsq
            (s.center (c.idx n)) D blowup_down, ← center_eq_comap_3]
        have etale_lifting_3 : ((s.boundary (c.idx n)).map (fun D => D.comap (blowup_seq_morphism_map s s' c n hnle))).map
              (ideal_sheaf_data_ker_of_morphism (s'.map n) (s'.center n)) ++ [(s'.center n).comap (s'.map n)]
            = (s.boundary (c.idx n + 1)).map
              (fun D => D.comap (blowup_seq_morphism_obj_arrow s s' c (n + 1) hj (c.idx n + 1) second_component_3)) := by
          rw [s.h_tower (c.idx n) idx_lt_length, List.map_append, List.map_map, List.map_map,
            List.map_cons, List.map_nil, ideal_sheaf_data_comap_eq, ← h_extra_42]
          congr 1
          apply List.map_congr_left
          intro D _
          exact (hST D).symm
        have hB1 : torsion_data.equivalent_non_top (s'.boundary (n + 1))
            (((s.boundary (c.idx n)).map (fun D => D.comap (blowup_seq_morphism_map s s' c n hnle))).map
              (ideal_sheaf_data_ker_of_morphism (s'.map n) (s'.center n)) ++
                [(s'.center n).comap (s'.map n)]) := by
          rw [s'.h_tower n hn, ideal_sheaf_data_comap_eq]
          exact ideal_sheaf_list_equivalence.perm_append
            (torsion_data.equivalent_non_top.map _ (pullback_ideal_top_is_top _ _) sub_equiv_mapped)
            (torsion_data.equivalent_non_top.Le_refl _)
        obtain ⟨r1, r2⟩ := h_defect_zero (n + 1) hj (c.idx (n + 1)) le_rfl (c.idx n + 1) second_component_3
          (fun t ht algebraic_integral_closure_valuation_characterization => c.cochain_idx_unique_between n hj t (by omega) algebraic_integral_closure_valuation_characterization)
        have hmi :
            blowup_seq_morphism_obj_arrow s s' c (n + 1) hj (c.idx (n + 1)) le_rfl = blowup_seq_morphism_map s s' c (n + 1) hj :=
          proj_at_idx_eq_full_map s s' c (n + 1) hj
        constructor
        · refine ideal_succ_mem.trans ?_
          rw [← hmi]
          exact r1
        · refine hB1.trans ?_
          rw [etale_lifting_3, ← hmi]
          exact r2
  obtain ⟨h_def_5, h_abs_m_bound⟩ := main s'.length le_rfl
  have e1 : (s.ideal s.length).comap c.top_stratum_inclusion
      = (s.ideal (c.idx s'.length)).comap (blowup_seq_morphism_map s s' c s'.length le_rfl) :=
    ideal_comap_eq_to_hom_compat (F := s.to_ideal_sheaf_data.toblowup_sequence.blowup_sequence_term) (fun n => s.ideal n) c.idx_length_eq
      (c.map s'.length le_rfl)
  have e2 : (s.boundary s.length).map (fun D => D.comap c.top_stratum_inclusion)
      = (s.boundary (c.idx s'.length)).map
        (fun D => D.comap (blowup_seq_morphism_map s s' c s'.length le_rfl)) :=
    ideal_list_map_eq_of_index_eq (F := s.to_ideal_sheaf_data.toblowup_sequence.blowup_sequence_term) (fun n => s.boundary n) c.idx_length_eq
      (c.map s'.length le_rfl)
  exact ⟨h_def_5.trans e1.symm, eq_subst_ideal_sheaf_smooth_resolution h_abs_m_bound e2⟩

end covering_data_ideal_sheaf_smooth_resolution

end ideal_sheaf_smooth_resolution

end
