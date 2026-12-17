import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.comap_subscheme_isomorphism
import Background.ideal_sheaf_conditions_2
import Background.boundary_pair_structure
import Background.ideal_sheaf_global_bound
import Background.ideal_closure_equivalence
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_comap
import Background.iterated_comap_ideal_sheaf
import Background.isovariant_data_transport
import Background.boundary_support_sets
import Background.monomial_ideal_ordering
import Background.monomial_ideal_sheaf
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

section Transport

theorem comap_identity_eq_self (B : Scheme.{u}) (E : List B.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (𝟙 B)) E = E := by
  have h : ∀ D : B.IdealSheafData, D.comap (𝟙 B) = D := fun D => by simp
  induction E with
  | nil => rfl
  | cons D E ih => rw [List.map_cons, h D, ih]

theorem comap_preserves_vanishing_locus {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData) (c : ℕ) :
    ideal_sheaf_vanishing_set (J.comap (eqToHom h)) c = (eqToHom h).base ⁻¹' ideal_sheaf_vanishing_set J c := by
  subst h
  simp

theorem mk_respects_equality {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F)
    (h : (torsion_data.mk k A p I m E).good_hypotheses) :
    (torsion_data.mk k A q J n F).good_hypotheses := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact h

theorem chain_boundary_extraction {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : tower_with_ideal_data p I m E) (i : ℕ) (hi : i ≤ s.length) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.iterated_boundary_list E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      rw [scheme_tower.iterated_boundary_list_zero]
      exact s.boundary_zero.symm
  | succ i ih =>
      intro hi
      have hlt : i < s.length := hi
      rw [scheme_tower.iterated_boundary_list_succ, ih (Nat.le_of_lt hlt)]
      exact (s.h_tower i hlt).symm

end Transport

section section_name_33

abbrev restrict_to_bounded_dim (T : torsion_data.{u}) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) :
    (S : torsion_data.{u}) → S.dim ≤ T.dim → S.tower_data_type :=
  fun S _ => A S

private theorem noetherian_implies_quasi_compact {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.IsNoetherian X) : AlgebraicGeometry.QuasiCompact f := by
  have := h
  infer_instance

private theorem smooth_implies_locally_of_finite_type_ideal_sheaf_smooth_resolution_3 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

theorem extend_validity_preserved (h_extra_25 : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    (update_resolution_data T s (s.ideal s.length) T.mult).good_hypotheses := by
  have hlen : s.length ≤ s.to_ideal_sheaf_data.length :=
    le_of_eq (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq s).symm
  have aeval_homogeneous_scaling_span_integrality_transcendence : Smooth (s.proj s.length ≫ T.stratum_inclusion) := by
    have h := tower_with_ideal_data.strat_morphisms_are_smooth generic_freeness_condition_holds hT s.to_ideal_sheaf_data
      s.length hlen
    rwa [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq] at h
  have hnz : gen_generic_preservation (s.ideal s.length) := by
    have h := tower_with_ideal_data.ideal_property generic_freeness_condition_holds hT
      s.to_ideal_sheaf_data s.length hlen
    rwa [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq] at h
  have h_regular_embedding_2 : tale_covering_condition (s.proj s.length ≫ T.stratum_inclusion) (s.boundary s.length) := by
    have h := tower_with_ideal_data.tower_boundary_property generic_freeness_condition_holds hT s.to_ideal_sheaf_data
      s.length hlen
    rwa [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_comp_proj_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq] at h
  have hno : AlgebraicGeometry.IsNoetherian (s.obj s.length) := by
    have h := tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hT s.to_ideal_sheaf_data
      s.length hlen
    rwa [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_obj_eq] at h
  exact ⟨hT.charZero, smooth_implies_locally_of_finite_type_ideal_sheaf_smooth_resolution_3 _ aeval_homogeneous_scaling_span_integrality_transcendence, hnz, hT.one_le_mult,
    noetherian_implies_quasi_compact _ hno, aeval_homogeneous_scaling_span_integrality_transcendence, h_regular_embedding_2⟩

theorem extension_dim_bounded (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    (update_resolution_data T s J μ).dim ≤ T.dim := by
  rw [construction_dim_equals_full_dim]
  have hlen : s.length ≤ s.to_ideal_sheaf_data.length :=
    le_of_eq (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq s).symm
  have h := hG.boundary_theory_cls.good_hyp_implies T hT s.to_ideal_sheaf_data s.length hlen
  rwa [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_obj_eq] at h

theorem boundary_ideal_satisfies_condition (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    factorization_with_support_condition (s.boundary s.length) (s.ideal s.length)
      (decomposition_first_component (s.boundary s.length) (s.ideal s.length)) (ideal_sheaf_data_from_section T s) := by
  have h := hG.boundary_ideal_decomposition_exists (update_resolution_data T s (s.ideal s.length) T.mult)
    (extend_validity_preserved hG hT s)
  exact h

theorem fiber_dimension_bounded (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    ∃ B : ℕ, ∀ x : ↥(s.obj s.length), ideal_sheaf_order (ideal_sheaf_data_from_section T s) x ≤ (B : ℕ∞) := by
  have boolean_component_weight := extend_validity_preserved hG hT s
  have hnz : gen_generic_preservation (s.ideal s.length) := boolean_component_weight.generic_preservation_2
  have hsplit := boundary_ideal_satisfies_condition hG hT s
  have h_gen_generic : gen_generic_preservation (ideal_sheaf_data_from_section T s) :=
    hsplit.decomposition_preserves_property_N hnz
  exact hG.boundary_theory_cls.torsion_good_hyp_2 (update_resolution_data T s (s.ideal s.length) T.mult) boolean_component_weight
    (ideal_sheaf_data_from_section T s) h_gen_generic

theorem fiber_dim_le_multiplicity (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (x : ↥(s.obj s.length)) :
    ideal_sheaf_order (ideal_sheaf_data_from_section T s) x ≤ ((section_multiplicity_bound T s : ℕ) : ℕ∞) := by
  obtain ⟨B, hB⟩ := fiber_dimension_bounded hG hT s
  have h : section_multiplicity_bound T s = global_bound_of_ideal_sheaf (ideal_sheaf_data_from_section T s) := rfl
  rw [h]
  exact pointwise_le_sup (ideal_sheaf_data_from_section T s) hB x

abbrev extend_by_fiber_data (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) : torsion_data.{u} :=
  update_resolution_data T s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)

theorem fiber_extension_valid (hG : boundary_pair_structure.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (hcont : mult_bound_nonempty_condition T s) :
    (extend_by_fiber_data T s).good_hypotheses := by
  have hbase : (update_resolution_data T s (s.ideal s.length) T.mult).good_hypotheses := extend_validity_preserved hG hT s
  have hsplit : factorization_with_support_condition (s.boundary s.length) (s.ideal s.length)
      (decomposition_first_component (s.boundary s.length) (s.ideal s.length)) (ideal_sheaf_data_from_section T s) :=
    boundary_ideal_satisfies_condition hG hT s
  have h_gen_preserved : gen_generic_preservation (s.ideal s.length) := hbase.generic_preservation_2
  have hnz : gen_generic_preservation (ideal_sheaf_data_from_section T s) :=
    hsplit.decomposition_preserves_property_N h_gen_preserved
  have h_nonzero_conductor : 1 ≤ section_multiplicity_bound T s :=
    le_trans hT.one_le_mult ((mult_bound_nonempty_iff T s).1 hcont).1
  exact ⟨hbase.charZero, hbase.locally_finite_type_13, hnz, h_nonzero_conductor, hbase.quasi_compact_hyp, hbase.smooth,
    hbase.tale_covering_3⟩

end section_name_33

section Round

theorem boundary_extraction_from_fiber_extension (hG : boundary_pair_structure.{u}) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : mult_bound_nonempty_condition T s) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
          (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
            (extension_dim_bounded hG hT s _ _))).toscheme_tower.tower_conditions
      (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult (s.boundary s.length) := by
  have hμ : T.mult ≤ section_multiplicity_bound T s := ((mult_bound_nonempty_iff T s).1 hcont).1
  have hTop : (update_resolution_data T s (s.ideal s.length) T.mult).good_hypotheses := extend_validity_preserved hG hT s
  have haux : (extend_by_fiber_data T s).good_hypotheses := fiber_extension_valid hG hT s hcont
  have hsplit : factorization_with_support_condition (s.boundary s.length) (s.ideal s.length)
      (decomposition_first_component (s.boundary s.length) (s.ideal s.length)) (ideal_sheaf_data_from_section T s) :=
    boundary_ideal_satisfies_condition hG hT s
  have dim_formula : (extend_by_fiber_data T s).dim ≤ n :=
    le_trans (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)) hdim
  have h_approximation_4 : (extend_by_fiber_data T s).multiplicity_bound_torsion_data_pullback_tower :=
    (torsion_data.multiplicity_bound_iff (extend_by_fiber_data T s)).2 fun x =>
      fiber_dim_le_multiplicity hG hT s x
  have add_order_eq_n := hspec.order_le (extend_by_fiber_data T s) haux dim_formula h_approximation_4
  exact tower_construction_satisfies_property hG hTop hsplit hμ
    (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
      (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))) add_order_eq_n

def construct_terminal_boundary_sequence (hG : boundary_pair_structure.{u}) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : mult_bound_nonempty_condition T s) :
    deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult
      (s.boundary s.length) :=
  scheme_tower.build_tower_object
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
        (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
          (extension_dim_bounded hG hT s _ _))).toscheme_tower
    (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult (s.boundary s.length)
    (boundary_extraction_from_fiber_extension hG hspec hT hdim s hcont)

@[simp]
theorem terminal_sequence_length_matches (hG : boundary_pair_structure.{u}) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : mult_bound_nonempty_condition T s) :
    (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).length =
      (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
        (extension_dim_bounded hG hT s _ _)).length := by
  exact deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved
    (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
      (extension_dim_bounded hG hT s _ _))

private theorem smooth_comap_nonempty {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    (hp : AlgebraicGeometry.Smooth p) (e : Y ≅ X) (N : X.IdealSheafData) (c : ℕ)
    (kernel_nonzero : (ideal_sheaf_vanishing_set N c).Nonempty) :
    (ideal_sheaf_vanishing_set (N.comap e.hom) c).Nonempty := by
  have := hp
  have : AlgebraicGeometry.Smooth e.inv := inferInstance
  obtain ⟨x, hx⟩ := kernel_nonzero
  have hcomp : (N.comap e.hom).comap e.inv = N := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id]
    simp
  have hsub := image_nonvanishing_locus_comap_subset k p e.inv (N.comap e.hom) c
  rw [hcomp] at hsub
  exact ⟨_, hsub (Set.mem_image_of_mem _ hx)⟩

theorem chain_length_positive (hG : boundary_pair_structure.{u}) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : mult_bound_nonempty_condition T s) :
    0 < (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
      (extension_dim_bounded hG hT s _ _)).length := by
  have haux : (extend_by_fiber_data T s).good_hypotheses := fiber_extension_valid hG hT s hcont
  have dim_formula : (extend_by_fiber_data T s).dim ≤ n :=
    le_trans (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)) hdim
  have h_approximation_4 : (extend_by_fiber_data T s).multiplicity_bound_torsion_data_pullback_tower :=
    (torsion_data.multiplicity_bound_iff (extend_by_fiber_data T s)).2 fun x =>
      fiber_dim_le_multiplicity hG hT s x
  have key : 0 < (A (extend_by_fiber_data T s)).length := by
    by_contra house_zero_eq_zero_house_function_and_theta_polynomials
    have hlen : (A (extend_by_fiber_data T s)).length = 0 := by omega
    have hres := hspec.ideal_sheaf_construction_has_property (extend_by_fiber_data T s) haux dim_formula h_approximation_4
    rw [tower_with_ideal_data.terminal_ideal_is_top_iff] at hres
    rw [tower_with_ideal_data.terminal_ideal_unfold] at hres
    rw [hlen] at hres
    rw [tower_with_ideal_data.derivation_closed_ideal_is_zero] at hres
    have := haux.charZero
    have char_coeff_nonneg : AlgebraicGeometry.Smooth ((A (extend_by_fiber_data T s)).composed_projection 0) :=
      tower_with_ideal_data.strat_morphisms_are_smooth generic_freeness_condition_holds haux
        (A (extend_by_fiber_data T s)) 0 (Nat.zero_le _)
    have kernel_nonzero : (ideal_sheaf_vanishing_set ((extend_by_fiber_data T s).ideal.comap
        (A (extend_by_fiber_data T s)).isoZero.hom) (extend_by_fiber_data T s).mult).Nonempty :=
      smooth_comap_nonempty ((A (extend_by_fiber_data T s)).composed_projection 0) char_coeff_nonneg
        (A (extend_by_fiber_data T s)).isoZero (extend_by_fiber_data T s).ideal
        (extend_by_fiber_data T s).mult (((mult_bound_nonempty_iff T s).1 hcont).2)
    exact absurd hres (Set.nonempty_iff_ne_empty.mp kernel_nonzero)
  exact key

theorem inverse_map_compatibility (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (hcont : mult_bound_nonempty_condition T s) :
    canonical_recursive_step hinv T (restrict_to_bounded_dim T A) s =
      s.build_combined_tower (construct_terminal_boundary_sequence hG hspec hT hdim s hcont) hinv := by
  have h := recursive_step_with_extension hinv T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
    (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))
    (boundary_extraction_from_fiber_extension hG hspec hT hdim s hcont)
  exact h

private theorem comap_commutes_with {A B : Scheme.{u}} (hAB : A = B)
    (F : List B.IdealSheafData) (J : B.IdealSheafData) :
    decomposition_second_component (List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB)) F)
        (J.comap (eqToHom hAB)) = (decomposition_second_component F J).comap (eqToHom hAB) := by
  subst hAB
  simp only [eqToHom_refl]
  rw [comap_identity_eq_self]
  simp

theorem of_extension (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult
      (s.boundary s.length))
    (ht : 0 < t.length)
    (h : (s.build_combined_tower t hinv).obj (s.build_combined_tower t hinv).length = t.obj t.length) :
    ideal_sheaf_data_from_section T (s.build_combined_tower t hinv) =
      (decomposition_second_component (t.boundary t.length) (t.ideal t.length)).comap (eqToHom h) := by
  have key : ∀ D : isov_data_structure.{u} T.base,
      D = (s.build_combined_tower t hinv).tower_step_to_data (s.build_combined_tower t hinv).length →
      ∀ hh : D.ratio_preimage_under_embedding = t.obj t.length,
        decomposition_second_component D.boundary D.ideal =
          (decomposition_second_component (t.boundary t.length) (t.ideal t.length)).comap (eqToHom hh) := by
    intro D hD
    subst hD
    rw [deformation_data_ideal_sheaf_smooth_resolution.concat_step_at_end s t hinv ht]
    intro hh
    simp only [isov_data_structure.transport_ideal_eq, isov_data_structure.transport_boundary_eq]
    exact comap_commutes_with hh (t.boundary t.length) (t.ideal t.length)
  exact key ((s.build_combined_tower t hinv).tower_step_to_data (s.build_combined_tower t hinv).length) rfl h

private def boundary_ideal_degree {k : Type u} [Field k] (D : isov_data_structure.{u} k) : ℕ :=
  global_bound_of_ideal_sheaf (decomposition_second_component D.boundary D.ideal)

private theorem boundary_ideal_degree_invariant {k : Type u} [Field k] (D : isov_data_structure.{u} k)
    {Y : Scheme.{u}} (hY : Y = D.ratio_preimage_under_embedding) :
    boundary_ideal_degree (D.image_indices (eqToIso hY)) = boundary_ideal_degree D := by
  subst hY
  rw [eqToIso_refl, isov_data_structure.transport_reflexive]

private theorem respects_equality_ideal_sheaf_smooth_resolution_5 {X : Scheme.{u}}
    {E F : List X.IdealSheafData} {I J M N : X.IdealSheafData} (hE : E = F) (hI : I = J)
    (h : factorization_with_support_condition F J M N) : factorization_with_support_condition E I M N := by
  subst hE
  subst hI
  exact h

private theorem to_equals {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : tower_with_ideal_data p I m E) (J : X.IdealSheafData) (c : ℕ) (i : ℕ) :
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution J c i
      = tower_with_ideal_data.iterated_comap_variant s J c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      exact congrArg
        (fun Z : (s.blowup_sequence_term i).IdealSheafData =>
          twisted_gl_map (Z.comap (s.blowup_sequence_step i)) (s.next_ideal_sheaf_data i) c) ih

private theorem constructed_chain_length_positive (hG : boundary_pair_structure.{u}) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : mult_bound_nonempty_condition T s) :
    0 < (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).length := by
  rw [terminal_sequence_length_matches hG hspec hT hdim s hcont]
  exact chain_length_positive hG hspec hT hdim s hcont

private theorem constructed_chain_boundary_matches (hG : boundary_pair_structure.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : mult_bound_nonempty_condition T s) :
    (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).boundary
        (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).length
      = (A (extend_by_fiber_data T s)).boundary (A (extend_by_fiber_data T s)).length :=
  chain_boundary_extraction (A (extend_by_fiber_data T s)) (A (extend_by_fiber_data T s)).length le_rfl

private theorem constructed_chain_ideal_matches (hG : boundary_pair_structure.{u}) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : mult_bound_nonempty_condition T s) :
    (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).ideal (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).length
      = tower_with_ideal_data.iterated_comap_variant (A (extend_by_fiber_data T s))
          (update_resolution_data T s (s.ideal s.length) T.mult).ideal
          (update_resolution_data T s (s.ideal s.length) T.mult).mult
          (A (extend_by_fiber_data T s)).length :=
  to_equals
    (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
      (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)))
    (s.ideal s.length) T.mult
    (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
      (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))).length

private theorem boundary_ideal_intersection_equals_ideal (hG : boundary_pair_structure.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : mult_bound_nonempty_condition T s) :
    decomposition_second_component
        ((construct_terminal_boundary_sequence hG hspec hT hdim s hcont).boundary
          (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).length)
        ((construct_terminal_boundary_sequence hG hspec hT hdim s hcont).ideal
          (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).length)
      = (A (extend_by_fiber_data T s)).ideal (A (extend_by_fiber_data T s)).length := by
  have h_mu_bound_2 : T.mult ≤ section_multiplicity_bound T s := ((mult_bound_nonempty_iff T s).1 hcont).1
  have hTop : (update_resolution_data T s (s.ideal s.length) T.mult).good_hypotheses := extend_validity_preserved hG hT s
  have haux : (extend_by_fiber_data T s).good_hypotheses := fiber_extension_valid hG hT s hcont
  have hsplit : factorization_with_support_condition (s.boundary s.length) (s.ideal s.length)
      (decomposition_first_component (s.boundary s.length) (s.ideal s.length)) (ideal_sheaf_data_from_section T s) :=
    boundary_ideal_satisfies_condition hG hT s
  have dim_formula : (extend_by_fiber_data T s).dim ≤ n :=
    le_trans (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)) hdim
  have h_approximation_4 : (extend_by_fiber_data T s).multiplicity_bound_torsion_data_pullback_tower :=
    (torsion_data.multiplicity_bound_iff (extend_by_fiber_data T s)).2 fun x =>
      fiber_dim_le_multiplicity hG hT s x
  have h_support_valuation := hspec.order_le (extend_by_fiber_data T s) haux dim_formula h_approximation_4
  have homogeneous_submodule_as_span := (main_split_and_support_properties hG hTop hsplit h_mu_bound_2 (A (extend_by_fiber_data T s)) h_support_valuation
      (A (extend_by_fiber_data T s)).length le_rfl).1
  have hvalid := extend_validity_preserved hG hTop (construct_terminal_boundary_sequence hG hspec hT hdim s hcont)
  exact hG.unique_pair_from_relation _ hvalid _ _
    (respects_equality_ideal_sheaf_smooth_resolution_5 (constructed_chain_boundary_matches hG hspec hT hdim s hcont)
      (constructed_chain_ideal_matches hG hspec hT hdim s hcont) homogeneous_submodule_as_span)

private theorem degree_strictly_less_than_bound (hG : boundary_pair_structure.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : mult_bound_nonempty_condition T s) :
    global_bound_of_ideal_sheaf ((A (extend_by_fiber_data T s)).ideal (A (extend_by_fiber_data T s)).length)
      < section_multiplicity_bound T s := by
  have h_mu_bound_2 : T.mult ≤ section_multiplicity_bound T s := ((mult_bound_nonempty_iff T s).1 hcont).1
  have mu_eq_one : 1 ≤ section_multiplicity_bound T s := le_trans hT.one_le_mult h_mu_bound_2
  have haux : (extend_by_fiber_data T s).good_hypotheses := fiber_extension_valid hG hT s hcont
  have dim_formula : (extend_by_fiber_data T s).dim ≤ n :=
    le_trans (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)) hdim
  have h_approximation_4 : (extend_by_fiber_data T s).multiplicity_bound_torsion_data_pullback_tower :=
    (torsion_data.multiplicity_bound_iff (extend_by_fiber_data T s)).2 fun x =>
      fiber_dim_le_multiplicity hG hT s x
  have hres := hspec.ideal_sheaf_construction_has_property (extend_by_fiber_data T s) haux dim_formula h_approximation_4
  rw [tower_with_ideal_data.terminal_ideal_is_top_iff, tower_with_ideal_data.terminal_ideal_unfold] at hres
  exact krull_dimension_bound_from_empty_locus (A (extend_by_fiber_data T s))
    (hspec.order_le (extend_by_fiber_data T s) haux dim_formula h_approximation_4) hres mu_eq_one

theorem degree_decreases_under_inverse (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (hcont : mult_bound_nonempty_condition T s) :
    section_multiplicity_bound T (canonical_recursive_step hinv T (restrict_to_bounded_dim T A) s) < section_multiplicity_bound T s := by
  have ht : 0 < (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).length :=
    constructed_chain_length_positive hG hspec hT hdim s hcont
  have hconv : section_multiplicity_bound T (s.build_combined_tower (construct_terminal_boundary_sequence hG hspec hT hdim s hcont) hinv)
      = global_bound_of_ideal_sheaf (decomposition_second_component
          ((construct_terminal_boundary_sequence hG hspec hT hdim s hcont).boundary
            (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).length)
          ((construct_terminal_boundary_sequence hG hspec hT hdim s hcont).ideal
            (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).length)) := by
    show boundary_ideal_degree ((s.build_combined_tower (construct_terminal_boundary_sequence hG hspec hT hdim s hcont) hinv).tower_step_to_data
      (s.build_combined_tower (construct_terminal_boundary_sequence hG hspec hT hdim s hcont) hinv).length) = _
    rw [deformation_data_ideal_sheaf_smooth_resolution.concat_step_at_end s (construct_terminal_boundary_sequence hG hspec hT hdim s hcont) hinv ht]
    exact boundary_ideal_degree_invariant _ _
  rw [inverse_map_compatibility hG hinv hspec hT hdim s hcont, hconv,
    boundary_ideal_intersection_equals_ideal hG hspec hT hdim s hcont]
  exact degree_strictly_less_than_bound hG hspec hT hdim s hcont

end Round

section section_scope_13

private theorem of_empty_chain_equals_degree (T : torsion_data.{u}) :
    section_multiplicity_bound T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) =
      global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) := by
  rfl

private theorem bound_on_continued_chain (hG : boundary_pair_structure.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) (N : ℕ)
    (cubic_diophantine_bound_for_helper_fn : ∀ f : ℕ, f ≤ N → mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f)) (f : ℕ) :
    f ≤ N →
      section_multiplicity_bound T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f) + f ≤
        global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) := by
  induction f with
  | zero =>
      intro _
      have h0 : section_multiplicity_bound T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) 0) =
          global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) := by
        rw [ideal_sheaf_seq_zero_eq_initial hinv T (restrict_to_bounded_dim T A)]
        exact of_empty_chain_equals_degree T
      omega
  | succ f ih =>
      intro hf
      have hf' : f ≤ N := by omega
      have hc := cubic_diophantine_bound_for_helper_fn f hf'
      have reduce_polynomial_identity_to_S := ideal_sheaf_seq_succ_when_active hinv T (restrict_to_bounded_dim T A) f hc
      have hlt := degree_decreases_under_inverse hG hinv hspec hT hdim
        (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f) hc
      have ih_result_4 := ih hf'
      rw [reduce_polynomial_identity_to_S]
      omega

theorem continuity_downward_monotone (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : (S : torsion_data.{u}) → S.dim ≤ T.dim → S.tower_data_type) {f g : ℕ} (hgf : g ≤ f)
    (h : mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T rc f)) :
    mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T rc g) := by
  by_contra hn
  have he := ideal_sheaf_seq_constant_after_inactive hinv T rc g hn f hgf
  rw [he] at h
  exact hn h

theorem bound_from_continuity (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) (f : ℕ)
    (hcont : mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f)) :
    section_multiplicity_bound T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f) + f ≤
      global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) :=
  bound_on_continued_chain hG hinv hspec hT hdim f
    (fun _g hg => continuity_downward_monotone hinv T (restrict_to_bounded_dim T A) hg hcont) f le_rfl

theorem maximal_chain_not_continuous (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) :
    ¬ mult_bound_nonempty_condition T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) := by
  intro hcont
  rw [ideal_sheaf_seq_reaches_stabilization hinv T (restrict_to_bounded_dim T A)] at hcont
  have cubic_diophantine_bound_for_helper_fn : ∀ f : ℕ, f ≤ global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1 →
      mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f) := by
    intro f hf
    by_contra hnc
    have he := ideal_sheaf_seq_constant_after_inactive hinv T (restrict_to_bounded_dim T A) f hnc
      (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1) hf
    rw [he] at hcont
    exact hnc hcont
  have hfin := bound_on_continued_chain hG hinv hspec hT hdim
    (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1) cubic_diophantine_bound_for_helper_fn
    (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1) le_rfl
  omega

theorem chain_stabilizes_beyond_boundary (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) (g : ℕ)
    (hg : global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1 ≤ g) :
    iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) g = resolve_to_stabilization hinv T (restrict_to_bounded_dim T A) := by
  have hnc : ¬ mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A)
      (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1)) := by
    rw [← ideal_sheaf_seq_reaches_stabilization hinv T (restrict_to_bounded_dim T A)]
    exact maximal_chain_not_continuous hG hinv hspec hT hdim
  rw [ideal_sheaf_seq_reaches_stabilization hinv T (restrict_to_bounded_dim T A)]
  exact ideal_sheaf_seq_constant_after_inactive hinv T (restrict_to_bounded_dim T A)
    (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1) hnc g hg

private theorem multiplicity_bound_from_sheaf_data {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (t : deformation_data_ideal_sheaf_smooth_resolution p I m E) (μ i : ℕ)
    (kernel_nonzero : (↑(t.center i).support : Set ↥(t.obj i)).Nonempty)
    (h_analytic_at_6 : ideal_sheaf_relation (t.obj i) (t.proj i ≫ p) (t.ideal i) μ
      (t.to_ideal_sheaf_data.boundary_support_union i) (t.center i)) :
    has_nonempty_center_and_certificate μ (t.tower_step_to_data i) := by
  refine ⟨kernel_nonzero, ?_⟩
  rw [deformation_data_ideal_sheaf_smooth_resolution.boundary_support_set_of_step]
  exact h_analytic_at_6

private theorem multiplicity_bound_in_continuous_chain (hG : boundary_pair_structure.{u}) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : mult_bound_nonempty_condition T s) (i : ℕ)
    (hi : i < (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).length) :
    has_nonempty_center_and_certificate T.mult ((construct_terminal_boundary_sequence hG hspec hT hdim s hcont).tower_step_to_data i) := by
  have haux : (extend_by_fiber_data T s).good_hypotheses := fiber_extension_valid hG hT s hcont
  have dim_formula : (extend_by_fiber_data T s).dim ≤ n :=
    le_trans (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)) hdim
  have h_approximation_4 : (extend_by_fiber_data T s).multiplicity_bound_torsion_data_pullback_tower :=
    (torsion_data.multiplicity_bound_iff (extend_by_fiber_data T s)).2 fun x =>
      fiber_dim_le_multiplicity hG hT s x
  have h_mu_bound_2 : T.mult ≤ section_multiplicity_bound T s := ((mult_bound_nonempty_iff T s).1 hcont).1
  have hTop : (update_resolution_data T s (s.ideal s.length) T.mult).good_hypotheses := extend_validity_preserved hG hT s
  have hsplit := boundary_ideal_satisfies_condition hG hT s
  have add_order_eq_n := hspec.order_le (extend_by_fiber_data T s) haux dim_formula h_approximation_4
  have h_cert_result := hspec.cert (extend_by_fiber_data T s) haux dim_formula h_approximation_4
  have kernel_nonzero := hspec.center_nonempty (extend_by_fiber_data T s) haux dim_formula h_approximation_4
  rw [terminal_sequence_length_matches hG hspec hT hdim s hcont] at hi
  have hprinc := local_splitting_at_each_step hG hTop hsplit h_mu_bound_2
    (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
      (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))) add_order_eq_n h_cert_result i hi
  have hidl : (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).ideal i =
      tower_with_ideal_data.iterated_comap_variant
        (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
          (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)))
        (s.ideal s.length) T.mult i :=
    to_equals
      (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
        (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)))
      (s.ideal s.length) T.mult i
  have h_vf_bound : (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).proj i =
      (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
        (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))).stratum_inclusion i :=
    scheme_tower.shift_proj_eq_original_proj
      (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
        (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))).toblowup_sequence i
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).to_ideal_sheaf_data.boundary i =
      (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
        (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))).boundary i := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq]
    exact chain_boundary_extraction
      (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
        (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))) i (le_of_lt hi)
  have hloc : (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).to_ideal_sheaf_data.boundary_support_union i =
      (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
        (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))).boundary_support_union i := by
    apply Set.ext
    intro x
    rw [tower_with_ideal_data.mem_boundary_support_iff
      (construct_terminal_boundary_sequence hG hspec hT hdim s hcont).to_ideal_sheaf_data i x]
    constructor
    · intro hx
      rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure] at hx
      exact (tower_with_ideal_data.mem_boundary_support_iff
        (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
          (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))) i x).2 hx
    · intro hx
      have hx' := (tower_with_ideal_data.mem_boundary_support_iff
        (apply_recursive_condition T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
          (extension_dim_bounded hG hT s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s))) i x).1 hx
      rw [← homogeneous_poly_eval_bound_galois_valuation_analytic_structure] at hx'
      exact hx'
  refine multiplicity_bound_from_sheaf_data (construct_terminal_boundary_sequence hG hspec hT hdim s hcont) T.mult i (kernel_nonzero i hi) ?_
  rw [h_vf_bound, hidl, hloc]
  exact hprinc

private theorem multiplicity_bound_in_chain_at_f (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) (f : ℕ) :
    ∀ i < (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f).length,
      has_nonempty_center_and_certificate T.mult ((iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f).tower_step_to_data i) := by
  induction f with
  | zero =>
      intro i hi
      rw [ideal_sheaf_seq_zero_eq_initial hinv T (restrict_to_bounded_dim T A)] at hi
      rw [trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2] at hi
      exact absurd hi (Nat.not_lt_zero i)
  | succ f ih =>
      by_cases hc : mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f)
      · have he : iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) (f + 1) =
            (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f).build_combined_tower
              (construct_terminal_boundary_sequence hG hspec hT hdim (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f) hc) hinv := by
          rw [ideal_sheaf_seq_succ_when_active hinv T (restrict_to_bounded_dim T A) f hc,
            inverse_map_compatibility hG hinv hspec hT hdim (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f) hc]
        rw [he]
        intro i hi
        exact deformation_data_ideal_sheaf_smooth_resolution.concat_preserves_transport_invariant _ _ hinv
          (fun D => has_nonempty_center_and_certificate T.mult D)
          (exists_has_nonempty_center_and_certificate hG.inductive_hypothesis_main_statement T.mult) ih
          (fun j hj => multiplicity_bound_in_continuous_chain hG hspec hT hdim _ hc j hj) i hi
      · rw [ideal_sheaf_seq_succ_when_inactive hinv T (restrict_to_bounded_dim T A) f hc]
        exact ih

theorem multiplicity_bound_in_maximal_chain (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n) (i : ℕ)
    (hi : i < (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).length) :
    has_nonempty_center_and_certificate T.mult ((resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).tower_step_to_data i) := by
  rw [ideal_sheaf_seq_reaches_stabilization hinv T (restrict_to_bounded_dim T A)] at hi ⊢
  exact multiplicity_bound_in_chain_at_f hG hinv hspec hT hdim _ i hi

theorem last_element_multiplicity_strictly_bounded (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) {n : ℕ}
    {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}} (hspec : full_inductive_property (fun d => d ≤ n) A B)
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (hdim : T.dim ≤ n)
    (x : ↥((resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).obj (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).length)) :
    ideal_sheaf_order (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))) x < ((T.mult : ℕ) : ℕ∞) := by
  have hB : ∀ y : ↥((resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).obj (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).length),
      ideal_sheaf_order (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))) y ≤
        ((section_multiplicity_bound T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) : ℕ) : ℕ∞) :=
    fun y => fiber_dim_le_multiplicity hG hT (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) y
  have : Nonempty
      ↥((resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).obj (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).length) := ⟨x⟩
  have kernel_nonzero : (ideal_sheaf_vanishing_set (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)))
      (global_bound_of_ideal_sheaf (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))))).Nonempty :=
    sup_level_set_nonempty (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))) hB
  have hnc : ¬ mult_bound_nonempty_condition T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) :=
    maximal_chain_not_continuous hG hinv hspec hT hdim
  rw [mult_bound_nonempty_iff] at hnc
  have hmax : section_multiplicity_bound T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) =
      global_bound_of_ideal_sheaf (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))) := rfl
  have hlt : global_bound_of_ideal_sheaf (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))) < T.mult := by
    by_contra hle
    push Not at hle
    exact hnc ⟨by rw [hmax]; exact hle, by rw [hmax]; exact kernel_nonzero⟩
  exact pointwise_lt_above_sup (ideal_sheaf_data_from_section T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))) hB hlt x

end section_scope_13

end ideal_sheaf_smooth_resolution

end
