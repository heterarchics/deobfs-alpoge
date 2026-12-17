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
import Background.tow_structure_preserved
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

private def identity_triple_construction {T : torsion_data.{u}} {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (hT : T.good_hypotheses) : truncation_data_structure T g where
  scheme_4 := T.scheme
  scheme_2 := Y
  witt_poly_var := 𝟙 T.scheme
  stratum_inclusion := T.stratum_inclusion
  ideal := T.ideal
  mult := T.mult
  boundary := T.boundary
  left := g
  top := 𝟙 Y
  witt_ghost_comp_bound := Category.id_comp T.stratum_inclusion
  dim_le := le_rfl
  isPullback := (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  valid := hT

theorem comap_multiplicity_commutes (hinv : ideal_sheaf_data_compat_class.{u}) (F : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (n : ℕ)
    (T : torsion_data.{u}) (hT : T.good_hypotheses) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (hbc : smoothness_data_bundle hinv F n T g k' q)
    (A : T.scheme.IdealSheafData) (y : ↥Y) :
    ideal_sheaf_order (A.comap g) y = ideal_sheaf_order A (g.base y) :=
  truncation_data_structure.ideal_comap_evaluation (identity_triple_construction g hT) hT hbc.order A y

theorem empty_support_preserved_under_comap (hinv : ideal_sheaf_data_compat_class.{u})
    (F : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (n : ℕ) (T : torsion_data.{u}) (hT : T.good_hypotheses)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (hbc : smoothness_data_bundle hinv F n T g k' q)
    (h : ideal_sheaf_vanishing_set T.ideal T.mult = ∅) :
    ideal_sheaf_vanishing_set (T.ideal.comap g) T.mult = ∅ := by
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (ideal_sheaf_vanishing_set_mem (T.ideal.comap g) T.mult y).1 hy
  rw [comap_multiplicity_commutes hinv F n T hT g k' q hbc T.ideal y] at hy'
  have hmem := (ideal_sheaf_vanishing_set_mem T.ideal T.mult _).2 hy'
  rw [h] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

private theorem triple_step_unfold_ideal_sheaf_smooth_resolution (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) :
    T.step_three s i =
      torsion_data.mk T.base (s.blowup_sequence_term i) (s.stratum_inclusion i ≫ T.stratum_inclusion) (s.ideal i) T.mult
        (s.boundary i) := rfl

theorem boundary_theory_class.last_step_dim_bound (exists_homogeneous_representative : boundary_theory_class.{u})
    (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    scheme_dim (s.obj s.length) ≤ T.dim :=
  exists_homogeneous_representative.good_hyp_implies T hT s.to_ideal_sheaf_data s.length le_rfl

theorem boundary_theory_class.last_step_valid (exists_homogeneous_representative : boundary_theory_class.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    (torsion_data.mk T.base (s.obj s.length) (s.proj s.length ≫ T.stratum_inclusion)
      (s.ideal s.length) T.mult (s.boundary s.length)).good_hypotheses := by
  have h := exists_homogeneous_representative.torsion_hypothesis_map T hT s.to_ideal_sheaf_data s.length le_rfl
  rw [triple_step_unfold_ideal_sheaf_smooth_resolution T s.to_ideal_sheaf_data s.length,
    tow_proj_index_eq s s.length] at h
  exact h

private theorem validity_respects_eq_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E : List X.IdealSheafData} (hI : I₁ = I₂) (hm : m₁ = m₂)
    (h : (torsion_data.mk k X p I₁ m₁ E).good_hypotheses) : (torsion_data.mk k X p I₂ m₂ E).good_hypotheses := by
  subst hI
  subst hm
  exact h

def covering_data_ideal_sheaf_smooth_resolution.triple_morphism_from_compatible_sequences {T T' : torsion_data.{u}} (g : T'.scheme ⟶ T.scheme)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (hdim : scheme_dim (s.obj s.length) ≤ T.dim)
    (complex_sign_to_zmod2 : (torsion_data.mk T.base (s.obj s.length) (s.proj s.length ≫ T.stratum_inclusion)
      (s.ideal s.length) T.mult (s.boundary s.length)).good_hypotheses) :
    truncation_data_structure T g where
  scheme_4 := s.obj s.length
  scheme_2 := s'.obj s'.length
  witt_poly_var := s.proj s.length
  stratum_inclusion := s.proj s.length ≫ T.stratum_inclusion
  ideal := s.ideal s.length
  mult := T.mult
  boundary := s.boundary s.length
  left := c.top_stratum_inclusion
  top := s'.proj s'.length
  witt_ghost_comp_bound := rfl
  dim_le := hdim
  isPullback := by
    have h := c.covering_data_terminal_pullback
    rwa [tow_proj_index_eq, tow_proj_index_eq] at h
  valid := complex_sign_to_zmod2

theorem comap_compat (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (h_dim_bound_5 : T.dim ≤ n) (h_dim_le : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (ideal_comap_eq_2 : T'.ideal = T.ideal.comap g)
    (boundary_equiv : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion)) :
    ideal_sheaf_data_from_section T' s' = (ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion := by
  have exists_homogeneous_representative := hG.boundary_theory_cls
  have h_dim_eq_sd := boundary_theory_class.last_step_dim_bound exists_homogeneous_representative T hT s
  have h_last_step_2 := boundary_theory_class.last_step_valid exists_homogeneous_representative T hT s
  have h_last_step := boundary_theory_class.last_step_valid exists_homogeneous_representative T' hT' s'
  have h_validity_respects_ideal := validity_respects_eq_ideal_sheaf_smooth_resolution_3 h_pair_fst h_nonzero_conductor h_last_step
  have log_bound := hbc.boundary_compat (covering_data_ideal_sheaf_smooth_resolution.triple_morphism_from_compatible_sequences g s s' c h_dim_eq_sd h_last_step_2)
    (s'.boundary s'.length) witness_pair_5.symm h_validity_respects_ideal
  have h0 : ideal_sheaf_data_from_section T' s' = decomposition_second_component (s'.boundary s'.length) (s'.ideal s'.length) :=
    rfl
  have h1 : ideal_sheaf_data_from_section T s = decomposition_second_component (s.boundary s.length) (s.ideal s.length) := rfl
  rw [h0, h1, h_pair_fst]
  exact log_bound

theorem monotone_under_comap_ideal_sheaf_smooth_resolution_2 (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion)) :
    section_multiplicity_bound T' s' ≤ section_multiplicity_bound T s := by
  have key : ideal_sheaf_data_from_section T' s' = (ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion :=
    comap_compat hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes
      imag_part_bound hbc s s' c h_pair_fst witness_pair_5
  have hvalid : (torsion_data.mk T.base (s.obj s.length) (s.to_ideal_sheaf_data.composed_projection s.length)
      (s.ideal s.length) T.mult (s.boundary s.length)).good_hypotheses :=
    hG.boundary_theory_cls.torsion_hypothesis_map T hT s.to_ideal_sheaf_data s.length le_rfl
  have add_order_eq_n_2 : ∀ (J : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      ideal_sheaf_order (J.comap c.top_stratum_inclusion) y = ideal_sheaf_order J (c.top_stratum_inclusion.base y) :=
    hbc.order (s.obj s.length) (s.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion s.length)
      (s.to_ideal_sheaf_data.composed_projection s.length) (s.ideal s.length) (s.boundary s.length) hvalid
      (tower_with_ideal_data.composed_projection_unfold s.to_ideal_sheaf_data s.length).symm
      (s'.obj s'.length) c.top_stratum_inclusion (s'.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion s'.length)
      c.covering_data_terminal_pullback
  have log_bound : ∀ y : ↥(s'.obj s'.length),
      ideal_sheaf_order (ideal_sheaf_data_from_section T' s') y ≤ (section_multiplicity_bound T s : ℕ∞) := by
    intro y
    have h1 : ideal_sheaf_order (ideal_sheaf_data_from_section T' s') y
        = ideal_sheaf_order (ideal_sheaf_data_from_section T s) (c.top_stratum_inclusion.base y) :=
      (congrArg (fun I : (s'.obj s'.length).IdealSheafData => ideal_sheaf_order I y) key).trans
        (add_order_eq_n_2 (ideal_sheaf_data_from_section T s) y)
    exact le_of_eq_of_le h1
      (fiber_dim_le_multiplicity hG hT s (c.top_stratum_inclusion.base y))
  show sSup {m : ℕ | ∃ x : ↥(s'.obj s'.length), (m : ℕ∞) ≤ ideal_sheaf_order (ideal_sheaf_data_from_section T' s') x}
      ≤ section_multiplicity_bound T s
  refine csSup_le' ?_
  intro m hm
  obtain ⟨y, hy⟩ := hm
  have hcast : (m : ℕ∞) ≤ (section_multiplicity_bound T s : ℕ∞) := hy.trans (log_bound y)
  exact_mod_cast hcast

private theorem sup_multiplicity_bounded {X : Scheme.{u}} (N : X.IdealSheafData) (S : Set ↥X)
    (K : ℕ) (h : ∀ m : ℕ, ∀ x ∈ S, (m : ℕ∞) ≤ ideal_sheaf_order N x → m ≤ K) :
    bound_on_set_of_ideal_sheaf N S ≤ K := by
  unfold bound_on_set_of_ideal_sheaf
  refine csSup_le' ?_
  intro m hmem
  obtain ⟨x, hx, h_deriv_on_ratfunc⟩ := hmem
  exact h m x hx h_deriv_on_ratfunc

theorem monotone_under_comap_ideal_sheaf_smooth_resolution_3 (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion)) :
    ideal_power_exponent T' s' ≤ ideal_power_exponent T s := by
  have exists_homogeneous_representative := hG.boundary_theory_cls
  have h_dim_eq_sd := boundary_theory_class.last_step_dim_bound exists_homogeneous_representative T hT s
  have h_last_step_2 := boundary_theory_class.last_step_valid exists_homogeneous_representative T hT s
  have h_sheaf : ∀ (ideal_sheaf_data_7 : (s.obj s.length).IdealSheafData) (y : ↥(s'.obj s'.length)),
      ideal_sheaf_order (ideal_sheaf_data_7.comap c.top_stratum_inclusion) y = ideal_sheaf_order ideal_sheaf_data_7 (c.top_stratum_inclusion.base y) :=
    fun ideal_sheaf_data_7 y =>
      truncation_data_structure.ideal_comap_evaluation (covering_data_ideal_sheaf_smooth_resolution.triple_morphism_from_compatible_sequences g s s' c h_dim_eq_sd h_last_step_2) hT
        hbc.order ideal_sheaf_data_7 y
  have hNM : ideal_sheaf_data_from_section T' s' = (ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion :=
    comap_compat hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes
      imag_part_bound hbc s s' c h_pair_fst witness_pair_5
  have log_bound : ideal_power_exponent T' s' =
      bound_on_set_of_ideal_sheaf (ideal_sheaf_data_from_section T' s') (ideal_sheaf_vanishing_set (s'.ideal s'.length) T'.mult) := rfl
  rw [log_bound]
  refine sup_multiplicity_bounded _ _ _ ?_
  intro m x' hx' hm
  have hEq1 : ideal_sheaf_order (s'.ideal s'.length) x' = ideal_sheaf_order (s.ideal s.length) (c.top_stratum_inclusion.base x') :=
    (congrArg (fun I => ideal_sheaf_order I x') h_pair_fst).trans (h_sheaf (s.ideal s.length) x')
  have aeval_eq_r : ideal_sheaf_order (ideal_sheaf_data_from_section T' s') x'
      = ideal_sheaf_order (ideal_sheaf_data_from_section T s) (c.top_stratum_inclusion.base x') :=
    (congrArg (fun I => ideal_sheaf_order I x') hNM).trans (h_sheaf (ideal_sheaf_data_from_section T s) x')
  have h1 : ((T'.mult : ℕ) : ℕ∞) ≤ ideal_sheaf_order (s'.ideal s'.length) x' :=
    (ideal_sheaf_vanishing_set_mem _ _ _).1 hx'
  have h_mult_eq_2 : ((T.mult : ℕ) : ℕ∞) = ((T'.mult : ℕ) : ℕ∞) := by rw [h_nonzero_conductor]
  have h3 : ((T.mult : ℕ) : ℕ∞) ≤ ideal_sheaf_order (s.ideal s.length) (c.top_stratum_inclusion.base x') :=
    h_mult_eq_2.trans_le (h1.trans_eq hEq1)
  have vec_in_lifted_ideal : c.top_stratum_inclusion.base x' ∈ ideal_sheaf_vanishing_set (s.ideal s.length) T.mult :=
    (ideal_sheaf_vanishing_set_mem _ _ _).2 h3
  have hle := valuation_bound_on_ideal_elements hG hT s (c.top_stratum_inclusion.base x') vec_in_lifted_ideal
  have hfin : ((m : ℕ) : ℕ∞) ≤ ((ideal_power_exponent T s : ℕ) : ℕ∞) := (hm.trans_eq aeval_eq_r).trans hle
  exact_mod_cast hfin

private theorem max_multiplicity_support_nonempty {X : Scheme.{u}} (N : X.IdealSheafData)
    (x₀ : ↥X)
    (hbound : ∀ x : ↥X,
      ideal_sheaf_order N x ≤ ((sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ ideal_sheaf_order N y} : ℕ) : ℕ∞)) :
    (ideal_sheaf_vanishing_set N (sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ ideal_sheaf_order N y})).Nonempty := by
  have kernel_nonzero : {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ ideal_sheaf_order N y}.Nonempty := by
    refine ⟨0, x₀, ?_⟩
    simp
  have hbdd : BddAbove {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ ideal_sheaf_order N y} := by
    refine ⟨sSup {m : ℕ | ∃ y : ↥X, (m : ℕ∞) ≤ ideal_sheaf_order N y}, ?_⟩
    intro m hm
    obtain ⟨y, hy⟩ := hm
    have h := hy.trans (hbound y)
    exact_mod_cast h
  obtain ⟨y, hy⟩ := Nat.sSup_mem kernel_nonzero hbdd
  exact ⟨y, (ideal_sheaf_vanishing_set_mem N _ y).2 hy⟩

theorem preserved_under_comap_ideal_sheaf_smooth_resolution_2 (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion))
    (hcont : mult_bound_nonempty_condition T' s') : mult_bound_nonempty_condition T s := by
  have hle : section_multiplicity_bound T' s' ≤ section_multiplicity_bound T s :=
    monotone_under_comap_ideal_sheaf_smooth_resolution_2 hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc s s'
      c h_pair_fst witness_pair_5
  unfold mult_bound_nonempty_condition at hcont ⊢
  obtain ⟨h1, h2⟩ := hcont
  obtain ⟨x', -⟩ := h2
  rw [h_nonzero_conductor] at h1
  refine ⟨le_trans h1 hle, ?_⟩
  have hbound : ∀ x : ↥(s.obj s.length),
      ideal_sheaf_order (ideal_sheaf_data_from_section T s) x ≤ ((section_multiplicity_bound T s : ℕ) : ℕ∞) :=
    fun x => fiber_dim_le_multiplicity hG hT s x
  exact max_multiplicity_support_nonempty (ideal_sheaf_data_from_section T s) (c.top_stratum_inclusion.base x') hbound

theorem preserved_under_comap_ideal_sheaf_smooth_resolution_3 (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion))
    (hcont : ideal_power_nontrivial T' s') : ideal_power_nontrivial T s := by
  have hle : ideal_power_exponent T' s' ≤ ideal_power_exponent T s :=
    monotone_under_comap_ideal_sheaf_smooth_resolution_3 hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc
      s s' c h_pair_fst witness_pair_5
  unfold ideal_power_nontrivial at hcont ⊢
  omega

private theorem comap_distributes_over_pow_sup {A B : Scheme.{u}} (f : A ⟶ B) (N J : B.IdealSheafData)
    (a b : ℕ) : (N ^ a ⊔ J ^ b).comap f = (N.comap f) ^ a ⊔ (J.comap f) ^ b := by
  simp only [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.comap_pow]

private theorem comap_pow_sup_commutes {A B : Scheme.{u}} (f : A ⟶ B)
    (N₁ N₂ : B.IdealSheafData) (M₁ M₂ : A.IdealSheafData) (a a' b b' : ℕ)
    (h₁ : M₁ = N₁.comap f) (h₂ : M₂ = N₂.comap f) (ha : a = a') (hb : b = b') :
    M₁ ^ a ⊔ M₂ ^ b = (N₁ ^ a' ⊔ N₂ ^ b').comap f := by
  subst h₁
  subst h₂
  subst ha
  subst hb
  exact (comap_distributes_over_pow_sup f N₁ N₂ _ _).symm

theorem blowup_functoriality (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion))
    (h_ideal_power_eq : ideal_power_exponent T' s' = ideal_power_exponent T s) :
    combined_ideal_sheaf_data T' s' = (combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion := by
  have hNM := comap_compat hG hinv n A T T' g hT hT' hdim dim_formula
    h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc s s' c h_pair_fst witness_pair_5
  unfold combined_ideal_sheaf_data
  exact comap_pow_sup_commutes _ _ _ _ _ T'.mult T.mult (ideal_power_exponent T' s') (ideal_power_exponent T s)
    hNM h_pair_fst h_nonzero_conductor h_ideal_power_eq

private theorem blowup_step_none_returns_original (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (rc : (S : torsion_data.{u}) → S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (update_resolution_data T s J μ).dim ≤ T.dim)
    (h : try_extend_resolution_step s J μ (rc (update_resolution_data T s J μ) hd) = none) :
    conditional_resolution_step hinv T rc s J μ = s := by
  have h1 : conditional_resolution_step hinv T rc s J μ = extend_resolution_with_inversion hinv s J μ (rc (update_resolution_data T s J μ) hd) := by
    unfold conditional_resolution_step
    exact dif_pos hd
  rw [h1]
  unfold extend_resolution_with_inversion
  rw [h]

private theorem blowup_step_some_extends (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (rc : (S : torsion_data.{u}) → S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hd : (update_resolution_data T s J μ).dim ≤ T.dim)
    (d : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (h : try_extend_resolution_step s J μ (rc (update_resolution_data T s J μ) hd) = some d) :
    conditional_resolution_step hinv T rc s J μ = s.build_combined_tower d hinv := by
  have h1 : conditional_resolution_step hinv T rc s J μ = extend_resolution_with_inversion hinv s J μ (rc (update_resolution_data T s J μ) hd) := by
    unfold conditional_resolution_step
    exact dif_pos hd
  rw [h1]
  unfold extend_resolution_with_inversion
  rw [h]

private def mk_compatible_square (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (hdim : scheme_dim (s.obj s.length) ≤ T.dim)
    (left_kernel_of_one_minus_eps : (update_resolution_data T s J μ).good_hypotheses) :
    truncation_data_structure T g where
  scheme_4 := s.obj s.length
  scheme_2 := s'.obj s'.length
  witt_poly_var := s.proj s.length
  stratum_inclusion := s.proj s.length ≫ T.stratum_inclusion
  ideal := J
  mult := μ
  boundary := s.boundary s.length
  left := c.top_stratum_inclusion
  top := s'.proj s'.length
  witt_ghost_comp_bound := rfl
  dim_le := hdim
  isPullback := by
    have h := c.covering_data_terminal_pullback
    rwa [tow_proj_index_eq, tow_proj_index_eq] at h
  valid := left_kernel_of_one_minus_eps

private theorem refinement_morphism_preserved {k₁ k₂ : Type u} [Field k₁] [Field k₂]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k₁)} {q : Y ⟶ Spec (CommRingCat.of k₂)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    {I' : Y.IdealSheafData} {m' : ℕ} {E' : List Y.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (s' : deformation_data_ideal_sheaf_smooth_resolution q I' m' E')
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (K : (s'.obj s'.length).IdealSheafData) (ν : ℕ)
    (f : s'.obj s'.length ⟶ s.obj s.length)
    (σ : tower_with_ideal_data (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (σ' : tower_with_ideal_data (s'.proj s'.length ≫ q) K ν (s'.boundary s'.length))
    (d : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (d' : deformation_data_ideal_sheaf_smooth_resolution (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length))
    (lin_diff_eq : try_extend_resolution_step s J μ σ = some d) (h_step_result_3 : try_extend_resolution_step s' K ν σ' = some d')
    (cc : covering_data_ideal_sheaf_smooth_resolution f σ'.toblowup_sequence σ.toblowup_sequence) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution f d'.to_sphereLike d.to_sphereLike) := by
  classical
  by_cases hm : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data σ).tower_conditions (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length)
  · by_cases hm' : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data σ').tower_conditions (s'.proj s'.length ≫ q)
        (s'.ideal s'.length) m' (s'.boundary s'.length)
    · have he : try_extend_resolution_step s J μ σ = some ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data σ).build_tower_object
          (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
        unfold try_extend_resolution_step
        exact dif_pos hm
      have coroot_commutes_with_other_e : try_extend_resolution_step s' K ν σ' = some ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data σ').build_tower_object
          (s'.proj s'.length ≫ q) (s'.ideal s'.length) m' (s'.boundary s'.length) hm') := by
        unfold try_extend_resolution_step
        exact dif_pos hm'
      have iterated_deriv_eq := Option.some.inj (lin_diff_eq.symm.trans he)
      have hdd' := Option.some.inj (h_step_result_3.symm.trans coroot_commutes_with_other_e)
      subst iterated_deriv_eq
      subst hdd'
      exact ⟨covering_data_ideal_sheaf_smooth_resolution.tomatrix_step_function_data_structure cc⟩
    · have hnone : try_extend_resolution_step s' K ν σ' = none := by
        unfold try_extend_resolution_step
        exact dif_neg hm'
      exact absurd (h_step_result_3.symm.trans hnone) (Option.some_ne_none d')
  · have hnone : try_extend_resolution_step s J μ σ = none := by
      unfold try_extend_resolution_step
      exact dif_neg hm
    exact absurd (lin_diff_eq.symm.trans hnone) (Option.some_ne_none d)

theorem blowup_morphism_under_empty_locus (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (h_inductive_prop : full_inductive_property (fun d => d ≤ n) A B)
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (h_dim_bound_5 : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_mult_ge_one : T'.mult = T.mult) (ideal_comap_eq_2 : T'.ideal = T.ideal.comap g)
    (boundary_equiv : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_ideal_eq_4 : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (left_kernel_of_one_minus_eps : (update_resolution_data T s J μ).good_hypotheses)
    (hJ' : (update_resolution_data T' s' (J.comap c.top_stratum_inclusion) μ).good_hypotheses)
    (add_order_eq_n_2 : ∀ x : ↥(s.obj s.length), ideal_sheaf_order J x ≤ (μ : ℕ∞))
    (hp_prime_exists : ∀ (h : (update_resolution_data T s J μ).dim ≤ T.dim)
      (h' : (update_resolution_data T' s' (J.comap c.top_stratum_inclusion) μ).dim ≤ T'.dim),
      try_extend_resolution_step s J μ (restrict_to_bounded_dim T A (update_resolution_data T s J μ) h) = none ↔
        try_extend_resolution_step s' (J.comap c.top_stratum_inclusion) μ
          (restrict_to_bounded_dim T' A (update_resolution_data T' s' (J.comap c.top_stratum_inclusion) μ) h') = none) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution g
      (conditional_resolution_step hinv T' (restrict_to_bounded_dim T' A) s' (J.comap c.top_stratum_inclusion) μ).to_ideal_sheaf_data.toblowup_sequence
      (conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s J μ).to_ideal_sheaf_data.toblowup_sequence) := by
  classical
  have exists_homogeneous_representative := hG.boundary_theory_cls
  have h_dim_eq_sd : scheme_dim (s.obj s.length) ≤ T.dim :=
    boundary_theory_class.last_step_dim_bound exists_homogeneous_representative T hT s
  have scheme_dim_le : scheme_dim (s'.obj s'.length) ≤ T'.dim :=
    boundary_theory_class.last_step_dim_bound exists_homogeneous_representative T' hT' s'
  have h_dim_le_n : scheme_dim (s'.obj s'.length) ≤ n := le_trans scheme_dim_le dim_formula
  have hd : (update_resolution_data T s J μ).dim ≤ T.dim := h_dim_eq_sd
  have hd' : (update_resolution_data T' s' (J.comap c.top_stratum_inclusion) μ).dim ≤ T'.dim := scheme_dim_le
  have hiff := hp_prime_exists hd hd'
  cases hq : try_extend_resolution_step s J μ (restrict_to_bounded_dim T A (update_resolution_data T s J μ) hd) with
  | none =>
      have norm_inv_two_rat_le_one : try_extend_resolution_step s' (J.comap c.top_stratum_inclusion) μ
          (restrict_to_bounded_dim T' A (update_resolution_data T' s' (J.comap c.top_stratum_inclusion) μ) hd') = none := hiff.mp hq
      rw [blowup_step_none_returns_original hinv T (restrict_to_bounded_dim T A) s J μ hd hq,
        blowup_step_none_returns_original hinv T' (restrict_to_bounded_dim T' A) s' (J.comap c.top_stratum_inclusion) μ hd' norm_inv_two_rat_le_one]
      exact ⟨c⟩
  | some d =>
      cases hq' : try_extend_resolution_step s' (J.comap c.top_stratum_inclusion) μ
          (restrict_to_bounded_dim T' A (update_resolution_data T' s' (J.comap c.top_stratum_inclusion) μ) hd') with
      | none => exact absurd (hq.symm.trans (hiff.mpr hq')) (Option.some_ne_none d)
      | some d' =>
          have h_sum_filter : stratification_lift c.top_stratum_inclusion
              (restrict_to_bounded_dim T' A (update_resolution_data T' s' (J.comap c.top_stratum_inclusion) μ) hd').toblowup_sequence
              (restrict_to_bounded_dim T A (update_resolution_data T s J μ) hd).toblowup_sequence :=
            hbc.rule (mk_compatible_square T T' g s s' c J μ h_dim_eq_sd left_kernel_of_one_minus_eps) add_order_eq_n_2 (s'.boundary s'.length)
              witness_pair_5.symm hJ' h_dim_le_n
          obtain ⟨cc⟩ := h_sum_filter.lift_implies_morphism_exists
          obtain ⟨e⟩ := refinement_morphism_preserved s s' J μ (J.comap c.top_stratum_inclusion) μ
            c.top_stratum_inclusion (restrict_to_bounded_dim T A (update_resolution_data T s J μ) hd)
            (restrict_to_bounded_dim T' A (update_resolution_data T' s' (J.comap c.top_stratum_inclusion) μ) hd') d d' hq hq' cc
          rw [blowup_step_some_extends hinv T (restrict_to_bounded_dim T A) s J μ hd d hq,
            blowup_step_some_extends hinv T' (restrict_to_bounded_dim T' A) s' (J.comap c.top_stratum_inclusion) μ
              hd' d' hq']
          exact (lift_preserves_relation_diff_field g s d s' d' hinv c e).lift_implies_morphism_exists

private theorem base_map_composition_ideal_sheaf_smooth_resolution_2 {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (a : ↥A) : (f ≫ g ≫ h).base a = h.base (g.base (f.base a)) := rfl

private noncomputable def extract_refinement_from_sigma {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : tower_with_ideal_data (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data σ).tower_conditions (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data σ).build_tower_object (s.proj s.length ≫ p) (s.ideal s.length) m
    (s.boundary s.length) hm

private theorem sigma_membership_preserved_under_base (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (left_kernel_of_one_minus_eps : (update_resolution_data T s J μ).good_hypotheses)
    (σ : tower_with_ideal_data (s.proj s.length ≫ T.stratum_inclusion) J μ (s.boundary s.length))
    (j : ℕ) (hj : j ≤ σ.toblowup_sequence.length) (z : ↥(σ.toblowup_sequence.blowup_sequence_term j))
    (hz : z ∈ ideal_sheaf_vanishing_set (σ.ideal j) μ) :
    (σ.toblowup_sequence.stratum_inclusion j).base z ∈ ideal_sheaf_vanishing_set J μ := by
  have complex_sign_to_zmod2 : ∀ l ≤ σ.toblowup_sequence.length, ((update_resolution_data T s J μ).step_three σ l).good_hypotheses := by
    intro l hl
    exact hG.boundary_theory_cls.torsion_hypothesis_map (update_resolution_data T s J μ) left_kernel_of_one_minus_eps σ l hl
  have hsub := tower_with_ideal_data.ideal_preimage_general_containment
    (ideal_pullback_compat_from_hypothesis hG.boundary_theory_cls)
    (update_resolution_data T s J μ) σ complex_sign_to_zmod2 μ le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toblowup_sequence.alg_indep_elim (Nat.zero_le j)).base z ∈ ideal_sheaf_vanishing_set (σ.ideal 0) μ := hsub hz
  rw [σ.derivation_closed_ideal_is_zero, hinv.smooth_comap_ideal_sheaf_sing_locus_pullback σ.toblowup_sequence.isoZero J μ] at h0
  have hcomp : (σ.toblowup_sequence.stratum_inclusion j).base z
      = (σ.toblowup_sequence.isoZero.hom).base ((σ.toblowup_sequence.alg_indep_elim (Nat.zero_le j)).base z) := by
    rw [blowup_sequence.cosimplicial_object_zeroth_map_formula]
    simp
  rw [hcomp]
  exact h0

private theorem extended_point_lifts_to_original (hG : boundary_pair_structure.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (left_kernel_of_one_minus_eps : (update_resolution_data T s J μ).good_hypotheses)
    (σ : tower_with_ideal_data (s.proj s.length ≫ T.stratum_inclusion) J μ (s.boundary s.length))
    (hm : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data σ).tower_conditions (s.proj s.length ≫ T.stratum_inclusion)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (i : ℕ) (hi₀ : s.length ≤ i)
    (hi : i < (s.build_combined_tower (extract_refinement_from_sigma s J μ σ hm) hinv).length)
    (z : ↥((s.build_combined_tower (extract_refinement_from_sigma s J μ σ hm) hinv).obj i))
    (hz : z ∈ ((s.build_combined_tower (extract_refinement_from_sigma s J μ σ hm) hinv).center i).support) :
    ∃ x : ↥(s.obj s.length), x ∈ ideal_sheaf_vanishing_set J μ ∧
      ((s.build_combined_tower (extract_refinement_from_sigma s J μ σ hm) hinv).proj i).base z = (s.proj s.length).base x := by
  have hdl : (extract_refinement_from_sigma s J μ σ hm).length = σ.toblowup_sequence.length := rfl
  rw [deformation_data_ideal_sheaf_smooth_resolution.concat_length_eq, hdl] at hi
  have proj_eq_stratum : ∀ j : ℕ, (extract_refinement_from_sigma s J μ σ hm).proj j = σ.toblowup_sequence.stratum_inclusion j := by
    intro j
    refine Eq.trans (deformation_data_ideal_sheaf_smooth_resolution.deformation_data_proj_eq_underlying_proj (extract_refinement_from_sigma s J μ σ hm) j) ?_
    exact scheme_tower.tow_preserved_ideal_sheaf_smooth_resolution_3 σ.toblowup_sequence j
  rcases Nat.eq_or_lt_of_le hi₀ with heq | hlt
  · subst heq
    have h_sigma_exists_2 : 0 < σ.toblowup_sequence.length := by omega
    have coordinate_satisfies_H : z ∈ ((s.tow_closure_append_def (extract_refinement_from_sigma s J μ σ hm)).center s.length).support := hz
    rw [deformation_data_ideal_sheaf_smooth_resolution.pushout_center_at_source_length s (extract_refinement_from_sigma s J μ σ hm)] at coordinate_satisfies_H
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.1 coordinate_satisfies_H
    have hz3 := AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.1 hz2
    have h_z_support : (σ.toblowup_sequence.isoZero.inv).base
        ((eqToHom (deformation_data_ideal_sheaf_smooth_resolution.tow_closure_append_obj_le_length s (extract_refinement_from_sigma s J μ σ hm)
          (le_refl s.length))).base z) ∈ ideal_sheaf_vanishing_set (σ.ideal 0) μ :=
      σ.h_tower_cond 0 h_sigma_exists_2 hz3
    have hx0 := sigma_membership_preserved_under_base hG hinv T s J μ left_kernel_of_one_minus_eps σ 0 (Nat.zero_le _) _ h_z_support
    refine ⟨(eqToHom (deformation_data_ideal_sheaf_smooth_resolution.tow_closure_append_obj_le_length s (extract_refinement_from_sigma s J μ σ hm)
      (le_refl s.length))).base z, ?_, ?_⟩
    · rw [blowup_sequence.tower_iso_zero_at_zero] at hx0
      have hcan : ∀ u : ↥(s.obj s.length),
          (σ.toblowup_sequence.isoZero.hom).base ((σ.toblowup_sequence.isoZero.inv).base u) = u := by
        intro u
        simp
      rwa [hcan] at hx0
    · rw [deformation_data_ideal_sheaf_smooth_resolution.combined_tower_proj_eq,
        deformation_data_ideal_sheaf_smooth_resolution.pushout_proj_within_source_length s (extract_refinement_from_sigma s J μ σ hm) (le_refl s.length)]
      exact AlgebraicGeometry.Scheme.Hom.comp_apply _ _ z
  · have h_card_bound_17 : i - s.length < σ.toblowup_sequence.length := by omega
    have coordinate_satisfies_H : z ∈ ((s.tow_closure_append_def (extract_refinement_from_sigma s J μ σ         hm)).center i).support := hz
    rw [deformation_data_ideal_sheaf_smooth_resolution.pushout_center_beyond_source_length s (extract_refinement_from_sigma                          s J μ σ hm) hlt] at coordinate_satisfies_H
    have hz2 := AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.1 coordinate_satisfies_H
    have hz3 : ((eqToHom (deformation_data_ideal_sheaf_smooth_resolution.tow_closure_append_obj_gt_length                   s (extract_refinement_from_sigma s J μ σ hm)
        hlt)).base z) ∈ ideal_sheaf_vanishing_set (σ.ideal (i - s.length))    μ :=
      σ.h_tower_cond (i - s.length) h_card_bound_17 hz2
    have hx0 := sigma_membership_preserved_under_base hG hinv T s J                       μ left_kernel_of_one_minus_eps σ (i - s.length)
      (le_of_lt h_card_bound_17) _ hz3
    refine ⟨_, hx0, ?_⟩
    rw [deformation_data_ideal_sheaf_smooth_resolution.combined_tower_proj_eq,
      deformation_data_ideal_sheaf_smooth_resolution.pushout_proj_beyond_source_length s (extract_refinement_from_sigma s J                        μ σ hm) hlt, proj_eq_stratum]
    exact base_map_composition_ideal_sheaf_smooth_resolution_2 _ _ _ z

private theorem image_avoids_morphism_range_when_empty (hG : boundary_pair_structure.{u})
    (hinv : ideal_sheaf_data_compat_class.{u})
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme) (hT : T.good_hypotheses)
    (n : ℕ) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) (left_kernel_of_one_minus_eps : (update_resolution_data T s J μ).good_hypotheses)
    (hempty : ideal_sheaf_vanishing_set (J.comap c.top_stratum_inclusion) μ = ∅)
    (σ : tower_with_ideal_data (s.proj s.length ≫ T.stratum_inclusion) J μ (s.boundary s.length))
    (hm : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data σ).tower_conditions (s.proj s.length ≫ T.stratum_inclusion)
      (s.ideal s.length) T.mult (s.boundary s.length))
    (D : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hD : D = s.build_combined_tower (extract_refinement_from_sigma s J μ σ hm) hinv)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < D.length)
    (z : ↥(D.obj i)) (hz : z ∈ (D.center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((D.proj i).base z) := by
  subst hD
  obtain ⟨x, hx, h_vf_bound⟩ :=
    extended_point_lifts_to_original hG hinv T s J μ left_kernel_of_one_minus_eps σ hm i hi₀ hi z hz
  intro hcon
  rw [h_vf_bound] at hcon
  have hsq : IsPullback c.top_stratum_inclusion (s'.proj s'.length) (s.proj s.length) g := by
    have h := c.covering_data_terminal_pullback
    rwa [tow_proj_index_eq, tow_proj_index_eq] at h
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hsq x y hcon.symm
  have h_dim_eq_sd := boundary_theory_class.last_step_dim_bound hG.boundary_theory_cls T hT s
  have h_last_step_2 := boundary_theory_class.last_step_valid hG.boundary_theory_cls T hT s
  have add_order_eq_n_2 : ideal_sheaf_order (J.comap c.top_stratum_inclusion) w = ideal_sheaf_order J (c.top_stratum_inclusion.base w) :=
    truncation_data_structure.ideal_comap_evaluation (covering_data_ideal_sheaf_smooth_resolution.triple_morphism_from_compatible_sequences g s s' c h_dim_eq_sd h_last_step_2) hT
      hbc.order J w
  have hmem : w ∈ ideal_sheaf_vanishing_set (J.comap c.top_stratum_inclusion) μ := by
    rw [ideal_sheaf_vanishing_set_mem, add_order_eq_n_2, hw]
    exact (ideal_sheaf_vanishing_set_mem J μ x).1 hx
  rw [hempty] at hmem
  simp only [Set.mem_empty_iff_false] at hmem

theorem blowup_image_avoids_range_empty_comap (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (h_inductive_prop : full_inductive_property (fun d => d ≤ n) A B)
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (h_good_hyp : T'.good_hypotheses) (h_dim_bound_5 : T.dim ≤ n) (h_dim_le : T'.dim ≤ n)
    (h_mult_ge_one : T'.mult = T.mult) (ideal_comap_eq_2 : T'.ideal = T.ideal.comap g)
    (boundary_equiv : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_ideal_eq_4 : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (equiv_non_top : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (left_kernel_of_one_minus_eps : (update_resolution_data T s J μ).good_hypotheses)
    (hempty : ideal_sheaf_vanishing_set (J.comap c.top_stratum_inclusion) μ = ∅)
    (i : ℕ) (hi₀ : s.length ≤ i) (hi : i < (conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s J μ).length)
    (z : ↥((conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s J μ).obj i))
    (hz : z ∈ ((conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s J μ).center i).support) (y : ↥T'.scheme) :
    g.base y ≠ ((conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s J μ).proj i).base z := by
  classical
  by_cases hd : (update_resolution_data T s J μ).dim ≤ T.dim
  · by_cases hm : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (apply_recursive_condition T (restrict_to_bounded_dim T A) s J μ hd)).tower_conditions
        (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult (s.boundary s.length)
    · exact image_avoids_morphism_range_when_empty hG hinv T T' g hT n A hbc s s' c J μ left_kernel_of_one_minus_eps hempty
        (apply_recursive_condition T (restrict_to_bounded_dim T A) s J μ hd) hm (conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s J μ)
        (recursive_step_with_extension hinv T (restrict_to_bounded_dim T A) s J μ hd hm) i hi₀ hi z hz y
    · exfalso
      have hrs : try_extend_resolution_step s J μ (restrict_to_bounded_dim T A (update_resolution_data T s J μ) hd) = none := by
        unfold try_extend_resolution_step
        exact dif_neg hm
      have h1 : conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s J μ
          = extend_resolution_with_inversion hinv s J μ (restrict_to_bounded_dim T A (update_resolution_data T s J μ) hd) := by
        unfold conditional_resolution_step
        exact dif_pos hd
      have he : conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s J μ = s := by
        rw [h1]
        unfold extend_resolution_with_inversion
        rw [hrs]
      rw [he] at hi
      omega
  · exfalso
    have he : conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s J μ = s := by
      unfold conditional_resolution_step
      exact dif_neg hd
    rw [he] at hi
    omega

private theorem blowup_step_is_identity_or_extension (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : (S : torsion_data.{u}) → S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    conditional_resolution_step hinv T rc s J μ = s ∨
      ∃ t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult
        (s.boundary s.length), conditional_resolution_step hinv T rc s J μ = s.build_combined_tower t hinv := by
  unfold conditional_resolution_step
  by_cases hd : (update_resolution_data T s J μ).dim ≤ T.dim
  · rw [dif_pos hd]
    unfold extend_resolution_with_inversion
    cases lin_diff_eq : try_extend_resolution_step s J μ (rc (update_resolution_data T s J μ) hd) with
    | none => exact Or.inl rfl
    | some d => exact Or.inr ⟨d, rfl⟩
  · rw [dif_neg hd]
    exact Or.inl rfl

theorem blowup_morphism_empty_comap_main (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B)
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion))
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (left_kernel_of_one_minus_eps : (update_resolution_data T s J μ).good_hypotheses)
    (hempty : ideal_sheaf_vanishing_set (J.comap c.top_stratum_inclusion) μ = ∅) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence
      (conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s J μ).to_ideal_sheaf_data.toblowup_sequence) := by
  rcases blowup_step_is_identity_or_extension hinv T (restrict_to_bounded_dim T A) s J μ with heq | ⟨t, heq⟩
  · rw [heq]
    exact ⟨c⟩
  · have h_ultrafilter_empty := blowup_image_avoids_range_empty_comap hG hinv n A B hspec T T' g hT hT' hdim
      dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc s s' c h_pair_fst witness_pair_5 J μ left_kernel_of_one_minus_eps hempty
    have inverse_compat : (s.build_combined_tower t hinv).toscheme_tower
        = s.toscheme_tower.build_combined_tower t.toscheme_tower := by
      rw [deformation_data_ideal_sheaf_smooth_resolution.combined_tower_tower_list_eq]
      rfl
    have hseq : (s.build_combined_tower t hinv).to_ideal_sheaf_data.toblowup_sequence
        = (s.toscheme_tower.build_combined_tower t.toscheme_tower).to_sphereLike :=
      congrArg (fun D : scheme_tower T.scheme => D.to_sphereLike) inverse_compat
    have h0 : ∀ i : ℕ, s.length ≤ i → i < (s.build_combined_tower t hinv).length →
        ∀ z : ↥((s.build_combined_tower t hinv).obj i), z ∈ ((s.build_combined_tower t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.build_combined_tower t hinv).proj i).base z := by
      rw [← heq]
      exact h_ultrafilter_empty
    have k_nonneg_2 : ∀ i : ℕ, s.length ≤ i → i < s.length + t.length →
        ∀ z : ↥((s.build_combined_tower t hinv).obj i), z ∈ ((s.build_combined_tower t hinv).center i).support →
          ∀ y : ↥T'.scheme, g.base y ≠ ((s.build_combined_tower t hinv).proj i).base z := by
      intro i kernel_preservation_bounded_height_polynomials_and_eigenform_exi hi
      refine h0 i kernel_preservation_bounded_height_polynomials_and_eigenform_exi ?_
      rw [deformation_data_ideal_sheaf_smooth_resolution.concat_length_eq]
      exact hi
    have h_vf_bound : ∀ i : ℕ,
        (s.build_combined_tower t hinv).toscheme_tower.proj i = (s.build_combined_tower t hinv).proj i := by
      intro i
      rw [deformation_data_ideal_sheaf_smooth_resolution.deformation_data_proj_eq_underlying_proj]
      exact (scheme_tower.to_sphereLike_proj (s.build_combined_tower t hinv).toscheme_tower i).symm
    have key : ∀ i : ℕ, s.toscheme_tower.length ≤ i →
        i < s.toscheme_tower.length + t.toscheme_tower.length →
        ∀ z : ↥((s.toscheme_tower.build_combined_tower t.toscheme_tower).obj i),
          z ∈ ((s.toscheme_tower.build_combined_tower t.toscheme_tower).center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((s.toscheme_tower.build_combined_tower t.toscheme_tower).proj i).base z := by
      rw [← inverse_compat]
      intro i kernel_preservation_bounded_height_polynomials_and_eigenform_exi hi z hz y
      rw [h_vf_bound i]
      exact k_nonneg_2 i kernel_preservation_bounded_height_polynomials_and_eigenform_exi hi z hz y
    rw [heq, hseq]
    exact covering_data_ideal_sheaf_smooth_resolution.shifted_cover_morphism_exists g s'.toscheme_tower s.toscheme_tower
      t.toscheme_tower c key

theorem cohomology_invariance_under_morphism (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B)
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion))
    (hcont : mult_bound_nonempty_condition T s) (hcont' : mult_bound_nonempty_condition T' s')
    (h_ideal_power_eq : section_multiplicity_bound T' s' = section_multiplicity_bound T s)
    (hp_prime_exists : ∀ (h : (update_resolution_data T s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)).dim ≤ T.dim)
      (h' : (update_resolution_data T' s' ((ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion)
        (section_multiplicity_bound T s)).dim ≤ T'.dim),
      try_extend_resolution_step s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
          (restrict_to_bounded_dim T A (update_resolution_data T s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)) h) = none ↔
        try_extend_resolution_step s' ((ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion) (section_multiplicity_bound T s)
          (restrict_to_bounded_dim T' A
            (update_resolution_data T' s' ((ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion) (section_multiplicity_bound T s)) h')
          = none) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution g
      (canonical_recursive_step hinv T' (restrict_to_bounded_dim T' A) s').to_ideal_sheaf_data.toblowup_sequence
      (canonical_recursive_step hinv T (restrict_to_bounded_dim T A) s).to_ideal_sheaf_data.toblowup_sequence) := by
  have hNM : ideal_sheaf_data_from_section T' s' = (ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion :=
    comap_compat hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes
      imag_part_bound hbc s s' c h_pair_fst witness_pair_5
  have left_kernel_of_one_minus_eps : (update_resolution_data T s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)).good_hypotheses :=
    fiber_extension_valid hG hT s hcont
  have hJ' : (update_resolution_data T' s' (ideal_sheaf_data_from_section T' s') (section_multiplicity_bound T' s')).good_hypotheses :=
    fiber_extension_valid hG hT' s' hcont'
  rw [hNM, h_ideal_power_eq] at hJ'
  have add_order_eq_n_2 : ∀ x : ↥(s.obj s.length),
      ideal_sheaf_order (ideal_sheaf_data_from_section T s) x ≤ ((section_multiplicity_bound T s : ℕ) : ℕ∞) :=
    fun x => fiber_dim_le_multiplicity hG hT s x
  have key := blowup_morphism_under_empty_locus hG hinv n A B hspec T T' g hT hT' hdim dim_formula
    h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc s s' c h_pair_fst witness_pair_5 (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
    left_kernel_of_one_minus_eps hJ' add_order_eq_n_2 hp_prime_exists
  have hL : canonical_recursive_step hinv T (restrict_to_bounded_dim T A) s
      = conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s) := rfl
  have hU : canonical_recursive_step hinv T' (restrict_to_bounded_dim T' A) s'
      = conditional_resolution_step hinv T' (restrict_to_bounded_dim T' A) s' (ideal_sheaf_data_from_section T' s') (section_multiplicity_bound T' s') := rfl
  rw [hNM, h_ideal_power_eq] at hU
  rw [hL, hU]
  exact key

private theorem well_defined_ideal_sheaf_construction (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : (S : torsion_data.{u}) → S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν) :
    conditional_resolution_step hinv T rc s J μ = conditional_resolution_step hinv T rc s K ν := by
  subst hJK
  subst hμν
  rfl

private theorem validity_preserved_under_equality (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : (update_resolution_data T s J μ).good_hypotheses) : (update_resolution_data T s K ν).good_hypotheses := by
  subst hJK
  subst hμν
  exact h

theorem cohomology_invariance_multiplicity_version (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B)
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion))
    (hcont : ideal_power_nontrivial T s) (hcont' : ideal_power_nontrivial T' s')
    (h_ideal_power_eq : ideal_power_exponent T' s' = ideal_power_exponent T s)
    (hp_prime_exists : ∀ (h : (update_resolution_data T s (combined_ideal_sheaf_data T s)
        (T.mult * ideal_power_exponent T s)).dim ≤ T.dim)
      (h' : (update_resolution_data T' s' ((combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion)
        (T.mult * ideal_power_exponent T s)).dim ≤ T'.dim),
      try_extend_resolution_step s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)
          (restrict_to_bounded_dim T A
            (update_resolution_data T s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)) h) = none ↔
        try_extend_resolution_step s' ((combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion) (T.mult * ideal_power_exponent T s)
          (restrict_to_bounded_dim T' A
            (update_resolution_data T' s' ((combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion)
              (T.mult * ideal_power_exponent T s)) h') = none) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution g
      (combined_recursive_step hinv T' (restrict_to_bounded_dim T' A) s').to_ideal_sheaf_data.toblowup_sequence
      (combined_recursive_step hinv T (restrict_to_bounded_dim T A) s).to_ideal_sheaf_data.toblowup_sequence) := by
  have h_ideal_eq_pushforward : combined_ideal_sheaf_data T' s' = (combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion :=
    blowup_functoriality hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes
      imag_part_bound hbc s s' c h_pair_fst witness_pair_5 h_ideal_power_eq
  have h_mu_bound_2 : T'.mult * ideal_power_exponent T' s' = T.mult * ideal_power_exponent T s := by
    rw [h_ideal_power_eq, h_nonzero_conductor]
  have left_kernel_of_one_minus_eps : (update_resolution_data T s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)).good_hypotheses :=
    scaled_tower_is_valid hG hT s hcont
  have h_j_ne_zero : (update_resolution_data T' s' (combined_ideal_sheaf_data T' s') (T'.mult * ideal_power_exponent T' s')).good_hypotheses :=
    scaled_tower_is_valid hG hT' s' hcont'
  have hJ' : (update_resolution_data T' s' ((combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion)
      (T.mult * ideal_power_exponent T s)).good_hypotheses :=
    validity_preserved_under_equality T' s' (combined_ideal_sheaf_data T' s')
      ((combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion) (T'.mult * ideal_power_exponent T' s')
      (T.mult * ideal_power_exponent T s) h_ideal_eq_pushforward h_mu_bound_2 h_j_ne_zero
  have add_order_eq_n_2 := valuation_bound_on_object_elements hG hT s hcont
  have hA : combined_recursive_step hinv T (restrict_to_bounded_dim T A) s
      = conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s) := rfl
  have hB0 : combined_recursive_step hinv T' (restrict_to_bounded_dim T' A) s'
      = conditional_resolution_step hinv T' (restrict_to_bounded_dim T' A) s' (combined_ideal_sheaf_data T' s')
        (T'.mult * ideal_power_exponent T' s') := rfl
  have hB : combined_recursive_step hinv T' (restrict_to_bounded_dim T' A) s'
      = conditional_resolution_step hinv T' (restrict_to_bounded_dim T' A) s' ((combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion)
        (T.mult * ideal_power_exponent T s) :=
    hB0.trans
      (well_defined_ideal_sheaf_construction hinv T' (restrict_to_bounded_dim T' A) s' (combined_ideal_sheaf_data T' s')
        ((combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion) (T'.mult * ideal_power_exponent T' s')
        (T.mult * ideal_power_exponent T s) h_ideal_eq_pushforward h_mu_bound_2)
  rw [hA, hB]
  exact blowup_morphism_under_empty_locus hG hinv n A B hspec T T' g hT hT' hdim dim_formula h_nonzero_conductor
    h_ideal_vanishes imag_part_bound hbc s s' c h_pair_fst witness_pair_5 (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)
    left_kernel_of_one_minus_eps hJ' add_order_eq_n_2 hp_prime_exists

theorem empty_set_when_multiplicity_decreases (hG : boundary_pair_structure.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion))
    (hlt : section_multiplicity_bound T' s' < section_multiplicity_bound T s) :
    ideal_sheaf_vanishing_set ((ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion) (section_multiplicity_bound T s) = ∅ := by
  have hNM : ideal_sheaf_data_from_section T' s' = (ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion :=
    comap_compat hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes
      imag_part_bound hbc s s' c h_pair_fst witness_pair_5
  refine Set.eq_empty_of_subset_empty ?_
  intro y hy
  have hy' := (ideal_sheaf_vanishing_set_mem ((ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion) (section_multiplicity_bound T s) y).1 hy
  rw [← hNM] at hy'
  have hle : ideal_sheaf_order (ideal_sheaf_data_from_section T' s') y ≤ ((section_multiplicity_bound T' s' : ℕ) : ℕ∞) :=
    fiber_dim_le_multiplicity hG hT' s' y
  have hcast : ((section_multiplicity_bound T s : ℕ) : ℕ∞) ≤ ((section_multiplicity_bound T' s' : ℕ) : ℕ∞) := hy'.trans hle
  have logHeight_nat_bound : section_multiplicity_bound T s ≤ section_multiplicity_bound T' s' := by exact_mod_cast hcast
  exact absurd logHeight_nat_bound (not_le.mpr hlt)

private theorem enat_mul_cancel_le (m p : ℕ) (hp : 1 ≤ p) (a : ℕ∞)
    (h : ((m * p : ℕ) : ℕ∞) ≤ ((p : ℕ) : ℕ∞) * a) : ((m : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact le_top
  · obtain ⟨a₀, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have h' : m * p ≤ p * a₀ := by exact_mod_cast h
    have h'' : p * m ≤ p * a₀ := by
      rw [Nat.mul_comm p m]
      exact h'
    have hle : m ≤ a₀ := Nat.le_of_mul_le_mul_left h'' (by omega)
    exact_mod_cast hle

theorem empty_set_when_multiplicity_decreases_alt (hG : boundary_pair_structure.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_pair_fst : s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion)
    (witness_pair_5 : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion))
    (hlt : ideal_power_exponent T' s' < ideal_power_exponent T s) :
    ideal_sheaf_vanishing_set ((combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion) (T.mult * ideal_power_exponent T s) = ∅ := by
  have exists_homogeneous_representative := hG.boundary_theory_cls
  have h_validity_respects_ideal := boundary_theory_class.last_step_valid exists_homogeneous_representative T' hT' s'
  have hchar : CharZero T'.base := h_validity_respects_ideal.charZero
  have hsmooth : AlgebraicGeometry.Smooth (s'.proj s'.length ≫ T'.stratum_inclusion) := h_validity_respects_ideal.smooth
  have hm1 : 1 ≤ T.mult := hT.one_le_mult
  have hp1 : 1 ≤ ideal_power_exponent T s := by omega
  have hNM : ideal_sheaf_data_from_section T' s' = (ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion :=
    comap_compat hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes
      imag_part_bound hbc s s' c h_pair_fst witness_pair_5
  have wronskian_vanishing_membership : (combined_ideal_sheaf_data T s).comap c.top_stratum_inclusion
      = ideal_sheaf_data_from_section T' s' ^ T.mult ⊔ s'.ideal s'.length ^ ideal_power_exponent T s := by
    unfold combined_ideal_sheaf_data
    rw [hNM, h_pair_fst]
    exact comap_distributes_over_pow_sup c.top_stratum_inclusion (ideal_sheaf_data_from_section T s) (s.ideal s.length) T.mult
      (ideal_power_exponent T s)
  rw [wronskian_vanishing_membership]
  refine Set.eq_empty_of_subset_empty ?_
  intro x hx
  exfalso
  have hx0 : ((T.mult * ideal_power_exponent T s : ℕ) : ℕ∞)
      ≤ ideal_sheaf_order (ideal_sheaf_data_from_section T' s' ^ T.mult ⊔ s'.ideal s'.length ^ ideal_power_exponent T s) x :=
    (ideal_sheaf_vanishing_set_mem _ _ _).1 hx
  have hsup : ideal_sheaf_order (ideal_sheaf_data_from_section T' s' ^ T.mult ⊔ s'.ideal s'.length ^ ideal_power_exponent T s) x
      = min (ideal_sheaf_order (ideal_sheaf_data_from_section T' s' ^ T.mult) x)
        (ideal_sheaf_order (s'.ideal s'.length ^ ideal_power_exponent T s) x) :=
    ideal_sheaf_order_sup _ _ x
  have exists_orthogonal_nilpotent_element := le_trans hx0 (le_of_eq hsup)
  have h_alpha_coord_eq : ((T.mult * ideal_power_exponent T s : ℕ) : ℕ∞)
      ≤ ideal_sheaf_order (ideal_sheaf_data_from_section T' s' ^ T.mult) x := le_trans exists_orthogonal_nilpotent_element (min_le_left _ _)
  have hxI : ((T.mult * ideal_power_exponent T s : ℕ) : ℕ∞)
      ≤ ideal_sheaf_order (s'.ideal s'.length ^ ideal_power_exponent T s) x := le_trans exists_orthogonal_nilpotent_element (min_le_right _ _)
  have h_restrict_le_2 : ideal_sheaf_order (s'.ideal s'.length ^ ideal_power_exponent T s) x
      = ((ideal_power_exponent T s : ℕ) : ℕ∞) * ideal_sheaf_order (s'.ideal s'.length) x :=
    order_function_power T'.base (s'.proj s'.length ≫ T'.stratum_inclusion) (s'.ideal s'.length)
      (ideal_power_exponent T s) x
  have h_val_power_is_int_pow : ideal_sheaf_order (ideal_sheaf_data_from_section T' s' ^ T.mult) x
      = ((T.mult : ℕ) : ℕ∞) * ideal_sheaf_order (ideal_sheaf_data_from_section T' s') x :=
    order_function_power T'.base (s'.proj s'.length ≫ T'.stratum_inclusion) (ideal_sheaf_data_from_section T' s') T.mult x
  have hA : ((T.mult : ℕ) : ℕ∞) ≤ ideal_sheaf_order (s'.ideal s'.length) x :=
    enat_mul_cancel_le T.mult (ideal_power_exponent T s) hp1 (ideal_sheaf_order (s'.ideal s'.length) x)
      (le_trans hxI (le_of_eq h_restrict_le_2))
  have h_mult_eq_3 : ((T'.mult : ℕ) : ℕ∞) = ((T.mult : ℕ) : ℕ∞) := by rw [h_nonzero_conductor]
  have hmem : x ∈ ideal_sheaf_vanishing_set (s'.ideal s'.length) T'.mult :=
    (ideal_sheaf_vanishing_set_mem _ _ _).2 (h_mult_eq_3.trans_le hA)
  have hb := valuation_bound_on_ideal_elements hG hT' s' x hmem
  have mult_times_exponent : ((T.mult * ideal_power_exponent T s : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * ideal_sheaf_order (ideal_sheaf_data_from_section T' s') x :=
    le_trans h_alpha_coord_eq (le_of_eq h_val_power_is_int_pow)
  have h_ideal_power_val : ((ideal_power_exponent T s * T.mult : ℕ) : ℕ∞)
      ≤ ((T.mult : ℕ) : ℕ∞) * ideal_sheaf_order (ideal_sheaf_data_from_section T' s') x := by
    rw [Nat.mul_comm (ideal_power_exponent T s) T.mult]
    exact mult_times_exponent
  have hC : ((ideal_power_exponent T s : ℕ) : ℕ∞) ≤ ideal_sheaf_order (ideal_sheaf_data_from_section T' s') x :=
    enat_mul_cancel_le (ideal_power_exponent T s) T.mult hm1 (ideal_sheaf_order (ideal_sheaf_data_from_section T' s') x) h_ideal_power_val
  have hfin : ((ideal_power_exponent T s : ℕ) : ℕ∞) ≤ ((ideal_power_exponent T' s' : ℕ) : ℕ∞) := le_trans hC hb
  have logHeight_nat_bound : ideal_power_exponent T s ≤ ideal_power_exponent T' s' := by exact_mod_cast hfin
  omega

end ideal_sheaf_smooth_resolution

end
