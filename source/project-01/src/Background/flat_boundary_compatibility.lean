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
import Background.triple_smooth_resolution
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

private theorem noetherian_obj_in_sequence (T : torsion_data.{u}) (hT : T.good_hypotheses)
    (u : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsNoetherian (u.obj i) := by
  have hlen : i ≤ u.to_ideal_sheaf_data.length := hi.trans_eq (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq u).symm
  have h := tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hT u.to_ideal_sheaf_data i hlen
  rwa [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_obj_eq] at h

private theorem flat_morphism_trivial_cartesian {X Y : Scheme.{u}} (g : Y ⟶ X)
    (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat g) (h_remaining_20 : blowup_sequence X) (sU : blowup_sequence Y)
    (hD : h_remaining_20.length = 0) (hU : sU.length = 0) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution g sU h_remaining_20) := by
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  refine ⟨covering_data_ideal_sheaf_smooth_resolution.mk_covering_map (covering_data_ideal_sheaf_smooth_resolution.flat_lift_chain_map_construction g (scheme_tower.to_diagram h_remaining_20) ?_
    (scheme_tower.to_diagram sU) ?_)⟩
  · intro i hi
    rw [scheme_tower.to_diagram_length h_remaining_20, hD] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact (scheme_tower.to_diagram_length sU).trans hU

private theorem base_case_trivial_boundary (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : (S : torsion_data.{u}) → S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism) :
    (iterate_resolution_sequence hinv T rc 0).to_ideal_sheaf_data.toblowup_sequence.length = 0 := by
  have h : (iterate_resolution_sequence hinv T rc 0).length = 0 := by
    rw [ideal_sheaf_seq_zero_eq_initial, trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2]
  exact (deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq (iterate_resolution_sequence hinv T rc 0)).trans h

private theorem extension_nonempty {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (σ : tower_with_ideal_data (s.proj s.length ≫ p) J μ (s.boundary s.length))
    (hm : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data σ).tower_conditions (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length)) :
    try_extend_resolution_step s J μ σ ≠ none := by
  have he : try_extend_resolution_step s J μ σ = some ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data σ).build_tower_object
      (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) hm) := by
    unfold try_extend_resolution_step
    exact dif_pos hm
  rw [he]
  exact Option.some_ne_none _

private theorem flat_pullback_ideal_boundary_compat {k k' : Type u} [Field k] [Field k'] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ X}
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (s' : deformation_data_ideal_sheaf_smooth_resolution q I' m' E') (hm : m' = m)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat g)
    (hI : I' = I.comap g)
    (hE : torsion_data.equivalent_non_top E' (E.map fun D => D.comap g))
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j)) :
    s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion ∧
      torsion_data.equivalent_non_top (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion) := by
  subst hm
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  exact covering_data_ideal_sheaf_smooth_resolution.flat_stratification_ideal_boundary_transfer s s' c hI hE hN hN'

private theorem boundary_compatibility_disjunction (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B)
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (hcont : mult_bound_nonempty_condition T s) :
    (mult_bound_nonempty_condition T' s' ∧ Nonempty (covering_data_ideal_sheaf_smooth_resolution g
        (canonical_recursive_step hinv T' (restrict_to_bounded_dim T' A) s').to_ideal_sheaf_data.toblowup_sequence
        (canonical_recursive_step hinv T (restrict_to_bounded_dim T A) s).to_ideal_sheaf_data.toblowup_sequence)) ∨
      Nonempty (covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence
        (canonical_recursive_step hinv T (restrict_to_bounded_dim T A) s).to_ideal_sheaf_data.toblowup_sequence) := by
  classical
  obtain ⟨h_pair_fst, witness_pair_5⟩ :=
    flat_pullback_ideal_boundary_compat s s' h_nonzero_conductor c hbc.flat h_ideal_vanishes imag_part_bound
      (noetherian_obj_in_sequence T hT s) (noetherian_obj_in_sequence T' hT' s')
  have hle : section_multiplicity_bound T' s' ≤ section_multiplicity_bound T s :=
    monotone_under_comap_ideal_sheaf_smooth_resolution_2 hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc
      s s' c h_pair_fst witness_pair_5
  have hNM : ideal_sheaf_data_from_section T' s' = (ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion :=
    comap_compat hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes
      imag_part_bound hbc s s' c h_pair_fst witness_pair_5
  have left_kernel_of_one_minus_eps : (update_resolution_data T s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)).good_hypotheses :=
    fiber_extension_valid hG hT s hcont
  have vanishing_set_empty : ideal_sheaf_vanishing_set ((ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion) (section_multiplicity_bound T s) = ∅ →
      Nonempty (covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence
        (canonical_recursive_step hinv T (restrict_to_bounded_dim T A) s).to_ideal_sheaf_data.toblowup_sequence) := by
    intro hempty
    have hL : canonical_recursive_step hinv T (restrict_to_bounded_dim T A) s
        = conditional_resolution_step hinv T (restrict_to_bounded_dim T A) s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s) := rfl
    rw [hL]
    exact blowup_morphism_empty_comap_main hG hinv n A B hspec T T' g hT hT' hdim dim_formula
      h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc s s' c h_pair_fst witness_pair_5 (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s)
      left_kernel_of_one_minus_eps hempty
  by_cases hcont' : mult_bound_nonempty_condition T' s'
  · by_cases heq : section_multiplicity_bound T' s' = section_multiplicity_bound T s
    · refine Or.inl ⟨hcont', ?_⟩
      refine cohomology_invariance_under_morphism hG hinv n A B hspec T T' g hT hT' hdim
        dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc s s' c h_pair_fst witness_pair_5 hcont hcont' heq ?_
      intro h h'
      refine iff_of_false ?_ ?_
      · exact extension_nonempty s (ideal_sheaf_data_from_section T s) (section_multiplicity_bound T s) _
          (boundary_extraction_from_fiber_extension hG hspec hT hdim s hcont)
      · have h_boundary_extraction := boundary_extraction_from_fiber_extension hG hspec hT' dim_formula s' hcont'
        rw [hNM, heq] at h_boundary_extraction
        exact extension_nonempty s' ((ideal_sheaf_data_from_section T s).comap c.top_stratum_inclusion) (section_multiplicity_bound T s) _
          h_boundary_extraction
    · refine Or.inr (vanishing_set_empty ?_)
      exact empty_set_when_multiplicity_decreases hG hinv n A T T' g hT hT'
        hdim dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc s s' c h_pair_fst witness_pair_5 (lt_of_le_of_ne hle heq)
  · refine Or.inr (vanishing_set_empty ?_)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact empty_set_when_multiplicity_decreases hG hinv n A T T' g hT hT'
        hdim dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc s s' c h_pair_fst witness_pair_5 hlt
    · have h1 : T'.mult ≤ section_multiplicity_bound T' s' := by
        rw [h_nonzero_conductor, heq]
        exact ((mult_bound_nonempty_iff T s).1 hcont).1
      have h2 : ¬ (ideal_sheaf_vanishing_set (ideal_sheaf_data_from_section T' s') (section_multiplicity_bound T' s')).Nonempty := fun hx =>
        hcont' ((mult_bound_nonempty_iff T' s').2 ⟨h1, hx⟩)
      have h3 := Set.not_nonempty_iff_eq_empty.mp h2
      rw [hNM, heq] at h3
      exact h3

theorem exists_compatible_extension (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B)
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion) (f : ℕ) :
    ∃ (f' : ℕ) (c : covering_data_ideal_sheaf_smooth_resolution g
        (iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f').to_ideal_sheaf_data.toblowup_sequence
        (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f).to_ideal_sheaf_data.toblowup_sequence),
      (iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f').ideal
          (iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f').length =
        ((iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f).ideal
          (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f).length).comap c.top_stratum_inclusion ∧
      torsion_data.equivalent_non_top
        ((iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f').boundary
          (iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f').length)
        (((iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f).boundary
          (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f).length).map fun D => D.comap c.top_stratum_inclusion) := by
  classical
  have key : ∀ j : ℕ, ∃ f' : ℕ, Nonempty (covering_data_ideal_sheaf_smooth_resolution g
      (iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f').to_ideal_sheaf_data.toblowup_sequence
      (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) j).to_ideal_sheaf_data.toblowup_sequence) := by
    intro j
    induction j with
    | zero =>
        exact ⟨0, flat_morphism_trivial_cartesian g hbc.flat _ _
          (base_case_trivial_boundary hinv T (restrict_to_bounded_dim T A))
          (base_case_trivial_boundary hinv T' (restrict_to_bounded_dim T' A))⟩
    | succ j ih =>
        obtain ⟨f', hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) j)
        · rcases boundary_compatibility_disjunction hG hinv n A B hspec T T' g hT hT' hdim dim_formula h_nonzero_conductor
            h_ideal_vanishes imag_part_bound hbc (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) j)
            (iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f') c hcont with ⟨hcont', hcmp⟩ | hcmp
          · refine ⟨f' + 1, ?_⟩
            rw [ideal_sheaf_seq_succ_when_active hinv T (restrict_to_bounded_dim T A) j hcont,
              ideal_sheaf_seq_succ_when_active hinv T' (restrict_to_bounded_dim T' A) f' hcont']
            exact hcmp
          · refine ⟨f', ?_⟩
            rw [ideal_sheaf_seq_succ_when_active hinv T (restrict_to_bounded_dim T A) j hcont]
            exact hcmp
        · refine ⟨f', ?_⟩
          rw [ideal_sheaf_seq_succ_when_inactive hinv T (restrict_to_bounded_dim T A) j hcont]
          exact ⟨c⟩
  obtain ⟨f', hc⟩ := key f
  obtain ⟨c⟩ := hc
  refine ⟨f', c, ?_⟩
  exact flat_pullback_ideal_boundary_compat (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f)
    (iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f') h_nonzero_conductor c hbc.flat h_ideal_vanishes imag_part_bound
    (noetherian_obj_in_sequence T hT (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) f))
    (noetherian_obj_in_sequence T' hT' (iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f'))

private theorem flat_structured_data_ideal_boundary_compat (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat g)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (s' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence) :
    s'.ideal s'.length = (s.ideal s.length).comap c.top_stratum_inclusion ∧
      torsion_data.equivalent_non_top (s'.boundary s'.length)
        ((s.boundary s.length).map fun D => D.comap c.top_stratum_inclusion) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    have h := tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hT s.to_ideal_sheaf_data i
      (by rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq]; exact hi)
    rwa [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_obj_eq] at h
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    have h := tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hT' s'.to_ideal_sheaf_data j
      (by rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq]; exact hj)
    rwa [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_obj_eq] at h
  exact flat_pullback_ideal_boundary_compat s s' h_nonzero_conductor c homogeneous_lift_valuation_coefficient_matrix_encoding h_ideal_vanishes imag_part_bound hN hN'

private theorem extension_ne_none_under_dim_bound (hG : boundary_pair_structure.{u}) (T : torsion_data.{u})
    (hT : T.good_hypotheses) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hcont : ideal_power_nontrivial T s) (K : (s.obj s.length).IdealSheafData) (ν : ℕ)
    (hK : combined_ideal_sheaf_data T s = K) (hν : T.mult * ideal_power_exponent T s = ν)
    (h : (update_resolution_data T s K ν).dim ≤ T.dim) :
    ¬ (try_extend_resolution_step s K ν (restrict_to_bounded_dim T A (update_resolution_data T s K ν) h) = none) := by
  subst hK
  subst hν
  exact extension_nonempty s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)
    (restrict_to_bounded_dim T A (update_resolution_data T s (combined_ideal_sheaf_data T s) (T.mult * ideal_power_exponent T s)) h)
    (truncation_satisfies_continuity_condition hG hT A s hcont)

private theorem nonempty_compatible_pair_exists (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B)
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution g
      (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)).to_ideal_sheaf_data.toblowup_sequence
      (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)).to_ideal_sheaf_data.toblowup_sequence) := by
  obtain ⟨f₁, c, hI, hB⟩ := exists_compatible_extension hG hinv n A B hspec T T' g hT
    hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1)
  have ideal_restriction_norm_bound : iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A)
      (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1) = resolve_to_stabilization hinv T (restrict_to_bounded_dim T A) :=
    (ideal_sheaf_seq_reaches_stabilization hinv T (restrict_to_bounded_dim T A)).symm
  have h_not_mult_bound : ¬ mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A)
      (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1)) := by
    rw [ideal_restriction_norm_bound]
    exact maximal_chain_not_continuous hG hinv hspec hT hdim
  have not_mult_bound : ¬ mult_bound_nonempty_condition T' (iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f₁) := by
    intro hc
    exact h_not_mult_bound (preserved_under_comap_ideal_sheaf_smooth_resolution_2 hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes
      imag_part_bound hbc
      (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1))
      (iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f₁) c hI hB hc)
  have h1 : iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A)
      (max f₁ (global_bound_of_ideal_sheaf (decomposition_second_component T'.boundary T'.ideal) + 1))
      = iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f₁ :=
    ideal_sheaf_seq_constant_after_inactive hinv T' (restrict_to_bounded_dim T' A) f₁ not_mult_bound
      (max f₁ (global_bound_of_ideal_sheaf (decomposition_second_component T'.boundary T'.ideal) + 1)) (le_max_left _ _)
  have h2 : iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A)
      (max f₁ (global_bound_of_ideal_sheaf (decomposition_second_component T'.boundary T'.ideal) + 1))
      = resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A) :=
    chain_stabilizes_beyond_boundary hG hinv hspec hT' dim_formula
      (max f₁ (global_bound_of_ideal_sheaf (decomposition_second_component T'.boundary T'.ideal) + 1)) (le_max_right _ _)
  have homogeneous_poly_norm_bound_variety_ideal_tools : iterate_resolution_sequence hinv T' (restrict_to_bounded_dim T' A) f₁ = resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A) :=
    h1.symm.trans h2
  refine ⟨?_⟩
  rw [← homogeneous_poly_norm_bound_variety_ideal_tools, ← ideal_restriction_norm_bound]
  exact c

theorem exists_compatible_pair_with_ideal_boundary_match (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B)
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion) (f : ℕ) :
    ∃ (f' : ℕ) (c : covering_data_ideal_sheaf_smooth_resolution g
        (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A))
          f').to_ideal_sheaf_data.toblowup_sequence
        (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))
          f).to_ideal_sheaf_data.toblowup_sequence),
      (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f').ideal
          (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f').length =
        ((iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) f).ideal
          (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) f).length).comap
            c.top_stratum_inclusion ∧
      torsion_data.equivalent_non_top
        ((iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f').boundary
          (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f').length)
        (((iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) f).boundary
          (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) f).length).map
            fun D => D.comap c.top_stratum_inclusion) := by
  have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat g := hbc.flat
  have key : ∀ m : ℕ, ∃ f' : ℕ, Nonempty (covering_data_ideal_sheaf_smooth_resolution g
      (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A))
        f').to_ideal_sheaf_data.toblowup_sequence
      (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))
        m).to_ideal_sheaf_data.toblowup_sequence) := by
    intro m
    induction m with
    | zero =>
        exact ⟨0, nonempty_compatible_pair_exists hG hinv n A B hspec T T' g hT hT' hdim dim_formula h_nonzero_conductor
          h_ideal_vanishes imag_part_bound hbc⟩
    | succ m ih =>
        obtain ⟨f₁, hc⟩ := ih
        obtain ⟨c⟩ := hc
        by_cases hcont : ideal_power_nontrivial T
            (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m)
        · obtain ⟨hI, hB⟩ := flat_structured_data_ideal_boundary_compat T T' g hT hT' homogeneous_lift_valuation_coefficient_matrix_encoding h_nonzero_conductor h_ideal_vanishes imag_part_bound
            (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m)
            (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁) c
          have h_dual_seq := ideal_sheaf_dual_seq_succ_when_active hinv T (restrict_to_bounded_dim T A)
            (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m hcont
          have hle := monotone_under_comap_ideal_sheaf_smooth_resolution_3 hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor
            h_ideal_vanishes imag_part_bound hbc
            (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m)
            (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁) c hI hB
          rcases hle.lt_or_eq with hlt | heq
          · have left_kernel_of_one_minus_eps := scaled_tower_is_valid hG hT
              (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m) hcont
            have hempty := empty_set_when_multiplicity_decreases_alt hG hinv n A
              T T' g hT hT' hdim dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc
              (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m)
              (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁) c hI hB
              hlt
            refine ⟨f₁, ?_⟩
            rw [h_dual_seq]
            exact blowup_morphism_empty_comap_main hG hinv n A B hspec T T' g hT hT'
              hdim dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc
              (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m)
              (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁) c hI hB
              (combined_ideal_sheaf_data T
                (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m))
              (T.mult * ideal_power_exponent T
                (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m)) left_kernel_of_one_minus_eps hempty
          · have ideal_power_exponent_ge_one : (1 : ℕ) ≤ ideal_power_exponent T
                (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m) := hcont
            have hcont' : ideal_power_nontrivial T'
                (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁) := by
              show (1 : ℕ) ≤ ideal_power_exponent T'
                (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁)
              exact le_trans ideal_power_exponent_ge_one heq.ge
            have fiber_product_exists := blowup_functoriality hG hinv n A T T' g hT hT' hdim
              dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc
              (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m)
              (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁) c hI hB
              heq
            have h_mult_ideal_power : T'.mult * ideal_power_exponent T'
                (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁)
                = T.mult * ideal_power_exponent T
                  (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m) := by
              rw [h_nonzero_conductor, heq]
            refine ⟨f₁ + 1, ?_⟩
            rw [h_dual_seq, ideal_sheaf_dual_seq_succ_when_active hinv T' (restrict_to_bounded_dim T' A)
              (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁ hcont']
            refine cohomology_invariance_multiplicity_version hG hinv n A B hspec T T' g hT hT'
              hdim dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc
              (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m)
              (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁) c hI hB
              hcont hcont' heq ?_
            intro h h'
            refine iff_of_false ?_ ?_
            · exact extension_ne_none_under_dim_bound hG T hT A
                (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m) hcont
                (combined_ideal_sheaf_data T
                  (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m))
                (T.mult * ideal_power_exponent T
                  (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m))
                rfl rfl h
            · exact extension_ne_none_under_dim_bound hG T' hT' A
                (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f₁) hcont'
                ((combined_ideal_sheaf_data T
                  (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m)).comap
                    c.top_stratum_inclusion)
                (T.mult * ideal_power_exponent T
                  (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m))
                fiber_product_exists h_mult_ideal_power h'
        · refine ⟨f₁, ?_⟩
          rw [ideal_sheaf_dual_seq_succ_when_inactive hinv T (restrict_to_bounded_dim T A)
            (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) m hcont]
          exact ⟨c⟩
  obtain ⟨f', hn⟩ := key f
  obtain ⟨c⟩ := hn
  exact ⟨f', c, flat_structured_data_ideal_boundary_compat T T' g hT hT' homogeneous_lift_valuation_coefficient_matrix_encoding h_nonzero_conductor h_ideal_vanishes imag_part_bound
    (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) f)
    (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f') c⟩

private theorem base_map_preserves_membership (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (hT : T.good_hypotheses) (σ : T.ultrafilter_limit_homomorphism)
    (j : ℕ) (hj : j ≤ σ.toblowup_sequence.length) (z : ↥(σ.toblowup_sequence.blowup_sequence_term j))
    (hz : z ∈ ideal_sheaf_vanishing_set (σ.ideal j) T.mult) :
    (σ.toblowup_sequence.stratum_inclusion j).base z ∈ ideal_sheaf_vanishing_set T.ideal T.mult := by
  have complex_sign_to_zmod2 : ∀ l ≤ σ.toblowup_sequence.length, (T.step_three σ l).good_hypotheses := by
    intro l hl
    exact hG.boundary_theory_cls.torsion_hypothesis_map T hT σ l hl
  have hsub := tower_with_ideal_data.ideal_preimage_general_containment
    (ideal_pullback_compat_from_hypothesis hG.boundary_theory_cls)
    T σ complex_sign_to_zmod2 T.mult le_rfl 0 j (Nat.zero_le j) hj
  have h0 : (σ.toblowup_sequence.alg_indep_elim (Nat.zero_le j)).base z ∈ ideal_sheaf_vanishing_set (σ.ideal 0) T.mult := hsub hz
  rw [σ.derivation_closed_ideal_is_zero, hinv.smooth_comap_ideal_sheaf_sing_locus_pullback σ.toblowup_sequence.isoZero T.ideal T.mult] at h0
  have hcomp : (σ.toblowup_sequence.stratum_inclusion j).base z
      = (σ.toblowup_sequence.isoZero.hom).base ((σ.toblowup_sequence.alg_indep_elim (Nat.zero_le j)).base z) := by
    rw [blowup_sequence.cosimplicial_object_zeroth_map_formula]
    simp
  rw [hcomp]
  exact h0

private theorem nonempty_compatible_pair_disjoint_support {X Y : Scheme.{u}} (g : Y ⟶ X)
    (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat g) (h_remaining_20 : blowup_sequence X) (sU : blowup_sequence Y)
    (hU : sU.length = 0)
    (h_forall_lt_length : ∀ i : ℕ, i < h_remaining_20.length → ∀ z : ↥(h_remaining_20.blowup_sequence_term i), z ∈ (h_remaining_20.center i).support →
      ∀ y : ↥Y, g.base y ≠ (h_remaining_20.stratum_inclusion i).base z) :
    Nonempty (covering_data_ideal_sheaf_smooth_resolution g sU h_remaining_20) := by
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  refine ⟨covering_data_ideal_sheaf_smooth_resolution.mk_covering_map (covering_data_ideal_sheaf_smooth_resolution.flat_lift_chain_map_construction g (scheme_tower.to_diagram h_remaining_20) ?_
    (scheme_tower.to_diagram sU) ?_)⟩
  · intro i hi z hz y
    rw [scheme_tower.to_diagram_length h_remaining_20] at hi
    have h_vf_bound : (scheme_tower.to_diagram h_remaining_20).proj i = h_remaining_20.stratum_inclusion i :=
      (scheme_tower.to_sphereLike_proj (scheme_tower.to_diagram h_remaining_20) i).symm.trans
        (scheme_tower.tow_preserved_ideal_sheaf_smooth_resolution_3 h_remaining_20 i)
    rw [h_vf_bound]
    exact h_forall_lt_length i hi z hz y
  · exact (scheme_tower.to_diagram_length sU).trans hU

private theorem compatible_pair_respects_equality {T T' : torsion_data.{u}} (g : T'.scheme ⟶ T.scheme)
    (S₁ S₂ : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (R₁ R₂ : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hS : S₁ = S₂) (hR : R₁ = R₂)
    (hex : ∃ c : covering_data_ideal_sheaf_smooth_resolution g S₁.to_ideal_sheaf_data.toblowup_sequence R₁.to_ideal_sheaf_data.toblowup_sequence,
      S₁.ideal S₁.length = (R₁.ideal R₁.length).comap c.top_stratum_inclusion ∧
      torsion_data.equivalent_non_top (S₁.boundary S₁.length)
        ((R₁.boundary R₁.length).map fun D => D.comap c.top_stratum_inclusion)) :
    ∃ c : covering_data_ideal_sheaf_smooth_resolution g S₂.to_ideal_sheaf_data.toblowup_sequence R₂.to_ideal_sheaf_data.toblowup_sequence,
      S₂.ideal S₂.length = (R₂.ideal R₂.length).comap c.top_stratum_inclusion ∧
      torsion_data.equivalent_non_top (S₂.boundary S₂.length)
        ((R₂.boundary R₂.length).map fun D => D.comap c.top_stratum_inclusion) := by
  subst hS
  subst hR
  exact hex

private theorem well_definedness_of_construction_ideal_sheaf_smooth_resolution (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J K : (s.obj s.length).IdealSheafData) (μ ν : ℕ) (hJK : J = K) (hμν : μ = ν)
    (h : ideal_sheaf_list_equivalence.valid_triple (update_resolution_data T s J μ)) :
    ideal_sheaf_list_equivalence.valid_triple (update_resolution_data T s K ν) := by
  subst hJK
  subst hμν
  exact h

private theorem well_definedness_morphism_property (hinv : ideal_sheaf_data_compat_class.{u})
    (T T' : torsion_data.{u})
    (S : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (S' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (f : S'.obj S'.length ⟶ S.obj S.length)
    (J : (S.obj S.length).IdealSheafData) (μ : ℕ)
    (K₁ K₂ : (S'.obj S'.length).IdealSheafData) (ν₁ ν₂ : ℕ)
    (hK : K₁ = K₂) (hν : ν₁ = ν₂)
    (h : stratification_lift f (resolve_structure_from_data hinv (update_resolution_data T' S' K₁ ν₁)).toblowup_sequence
      (resolve_structure_from_data hinv (update_resolution_data T S J μ)).toblowup_sequence) :
    stratification_lift f (resolve_structure_from_data hinv (update_resolution_data T' S' K₂ ν₂)).toblowup_sequence
      (resolve_structure_from_data hinv (update_resolution_data T S J μ)).toblowup_sequence := by
  subst hK
  subst hν
  exact h

private theorem morphism_property_from_compatible_pair (hinv : ideal_sheaf_data_compat_class.{u})
    (exists_homogeneous_representative : boundary_theory_class.{u})
    (n : ℕ) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion)
    (S : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (S' : deformation_data_ideal_sheaf_smooth_resolution T'.stratum_inclusion T'.ideal T'.mult T'.boundary)
    (c : covering_data_ideal_sheaf_smooth_resolution g S'.to_ideal_sheaf_data.toblowup_sequence S.to_ideal_sheaf_data.toblowup_sequence)
    (h_nonzero_conductor : T'.mult = T.mult)
    (ideal_comap_eq_3 : S'.ideal S'.length = (S.ideal S.length).comap c.top_stratum_inclusion)
    (h_equiv_boundary : torsion_data.equivalent_non_top (S'.boundary S'.length)
      ((S.boundary S.length).map fun D => D.comap c.top_stratum_inclusion))
    (valid_triple_2 : ideal_sheaf_list_equivalence.valid_triple (update_resolution_data T S (S.ideal S.length) T.mult))
    (h_valid_triple : ideal_sheaf_list_equivalence.valid_triple
      (update_resolution_data T' S' (S'.ideal S'.length) T'.mult)) :
    stratification_lift c.top_stratum_inclusion
      (resolve_structure_from_data hinv (update_resolution_data T' S' (S'.ideal S'.length) T'.mult)).toblowup_sequence
      (resolve_structure_from_data hinv (update_resolution_data T S (S.ideal S.length) T.mult)).toblowup_sequence := by
  have h_dim_eq_sd := boundary_theory_class.last_step_dim_bound exists_homogeneous_representative T hT S
  have h_last_step_2 := boundary_theory_class.last_step_valid exists_homogeneous_representative T hT S
  have valid_triple_3 : ideal_sheaf_list_equivalence.valid_triple
      (update_resolution_data T' S' ((S.ideal S.length).comap c.top_stratum_inclusion) T.mult) :=
    well_definedness_of_construction_ideal_sheaf_smooth_resolution T' S' (S'.ideal S'.length)
      ((S.ideal S.length).comap c.top_stratum_inclusion) T'.mult T.mult ideal_comap_eq_3 h_nonzero_conductor h_valid_triple
  have log_bound := hbc.smoothness_condition_2 (covering_data_ideal_sheaf_smooth_resolution.triple_morphism_from_compatible_sequences g S S' c h_dim_eq_sd h_last_step_2) valid_triple_2
    (S'.boundary S'.length) h_equiv_boundary.symm valid_triple_3
  exact well_definedness_morphism_property hinv T T' S S' c.top_stratum_inclusion (S.ideal S.length)
    T.mult ((S.ideal S.length).comap c.top_stratum_inclusion) (S'.ideal S'.length) T.mult T'.mult ideal_comap_eq_3.symm
    h_nonzero_conductor.symm log_bound

private theorem morphism_property_under_matching_conditions (hG : boundary_pair_structure.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ)
    (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B)
    (T T' : torsion_data.{u}) (g : T'.scheme ⟶ T.scheme)
    (hT : T.good_hypotheses) (hT' : T'.good_hypotheses) (hdim : T.dim ≤ n) (dim_formula : T'.dim ≤ n)
    (h_nonzero_conductor : T'.mult = T.mult) (h_ideal_vanishes : T'.ideal = T.ideal.comap g)
    (imag_part_bound : torsion_data.equivalent_non_top T'.boundary (T.boundary.map fun D => D.comap g))
    (hbc : smoothness_data_bundle hinv A n T g T'.base T'.stratum_inclusion) :
    stratification_lift g (resolution_main_result hinv T' (restrict_to_bounded_dim T' A)).toblowup_sequence
      (resolution_main_result hinv T (restrict_to_bounded_dim T A)).toblowup_sequence := by
  classical
  by_cases hemp : ideal_sheaf_vanishing_set T'.ideal T'.mult = ∅
  · have hU : (resolution_main_result hinv T' (restrict_to_bounded_dim T' A)).toblowup_sequence.length = 0 :=
      flip_length_zero hinv T' A hemp
    have h_forall_lt_length : ∀ i : ℕ, i < (resolution_main_result hinv T (restrict_to_bounded_dim T A)).toblowup_sequence.length →
        ∀ z : ↥((resolution_main_result hinv T (restrict_to_bounded_dim T A)).toblowup_sequence.blowup_sequence_term i),
          z ∈ ((resolution_main_result hinv T (restrict_to_bounded_dim T A)).toblowup_sequence.center i).support →
          ∀ y : ↥T'.scheme,
            g.base y ≠ ((resolution_main_result hinv T (restrict_to_bounded_dim T A)).toblowup_sequence.stratum_inclusion i).base z := by
      intro i hi z hz y hcon
      have hz' : z ∈ ideal_sheaf_vanishing_set ((resolution_main_result hinv T (restrict_to_bounded_dim T A)).ideal i) T.mult :=
        (resolution_main_result hinv T (restrict_to_bounded_dim T A)).h_tower_cond i hi hz
      have v_le_bound_expr := base_map_preserves_membership hG hinv T hT (resolution_main_result hinv T (restrict_to_bounded_dim T A)) i
        (le_of_lt hi) z hz'
      rw [← hcon] at v_le_bound_expr
      have h_comap_mult_commutes := comap_multiplicity_commutes hinv A n T hT g T'.base T'.stratum_inclusion hbc T.ideal y
      have hmem : y ∈ ideal_sheaf_vanishing_set T'.ideal T'.mult := by
        rw [ideal_sheaf_vanishing_set_mem, h_ideal_vanishes, h_nonzero_conductor, h_comap_mult_commutes]
        exact (ideal_sheaf_vanishing_set_mem T.ideal T.mult (g.base y)).1 v_le_bound_expr
      rw [hemp] at hmem
      simp only [Set.mem_empty_iff_false] at hmem
    obtain ⟨cc⟩ := nonempty_compatible_pair_disjoint_support g hbc.flat
      (resolution_main_result hinv T (restrict_to_bounded_dim T A)).toblowup_sequence
      (resolution_main_result hinv T' (restrict_to_bounded_dim T' A)).toblowup_sequence hU h_forall_lt_length
    exact cc.covering_data_implies_relation
  · have h_extension : (ideal_sheaf_vanishing_set T'.ideal T'.mult).Nonempty := Set.nonempty_iff_ne_empty.2 hemp
    have type_nonempty : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := by
      rcases Set.eq_empty_or_nonempty (ideal_sheaf_vanishing_set T.ideal T.mult) with h | h
      · exfalso
        apply hemp
        rw [h_ideal_vanishes, h_nonzero_conductor]
        exact empty_support_preserved_under_comap hinv A n T hT g T'.base T'.stratum_inclusion hbc h
      · exact h
    obtain ⟨f', hc⟩ := exists_compatible_pair_with_ideal_boundary_match hG hinv n A B hspec T T' g hT hT'
      hdim dim_formula h_nonzero_conductor h_ideal_vanishes imag_part_bound hbc (ideal_power_exponent T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) + 1)
    have not_ideal_power_nontrivial : ¬ ideal_power_nontrivial T
        (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A))
          (ideal_power_exponent T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) + 1)) := by
      rw [← ideal_sheaf_dual_reaches_stabilization hinv T (restrict_to_bounded_dim T A)]
      exact base_truncation_not_continuous hG hinv hspec hT hdim
    have h_not_ideal_power : ¬ ideal_power_nontrivial T'
        (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f') := by
      obtain ⟨c0, h1, h2⟩ := hc
      intro hcont
      exact not_ideal_power_nontrivial (preserved_under_comap_ideal_sheaf_smooth_resolution_3 hG hinv n A T T' g hT hT' hdim dim_formula h_nonzero_conductor
        h_ideal_vanishes imag_part_bound hbc _ _ c0 h1 h2 hcont)
    have h_not_power_nontrivial : ¬ ideal_power_nontrivial T'
        (iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A))
          (ideal_power_exponent T' (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) + 1)) := by
      rw [← ideal_sheaf_dual_reaches_stabilization hinv T' (restrict_to_bounded_dim T' A)]
      exact base_truncation_not_continuous hG hinv hspec hT' dim_formula
    have iterate_multiplicity_resolution_2 : iterate_multiplicity_resolution hinv T' (restrict_to_bounded_dim T' A) (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f'
        = resolve_multiplicity_sequence hinv T' (restrict_to_bounded_dim T' A) := by
      rw [ideal_sheaf_dual_reaches_stabilization hinv T' (restrict_to_bounded_dim T' A)]
      rcases le_total f' (ideal_power_exponent T' (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) + 1) with h | h
      · exact (ideal_sheaf_dual_seq_constant_after_inactive hinv T' (restrict_to_bounded_dim T' A)
          (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) f' h_not_ideal_power _ h).symm
      · exact ideal_sheaf_dual_seq_constant_after_inactive hinv T' (restrict_to_bounded_dim T' A)
          (resolve_to_stabilization hinv T' (restrict_to_bounded_dim T' A)) _ h_not_power_nontrivial f' h
    obtain ⟨c, ideal_comap_eq_3, h_equiv_boundary⟩ := compatible_pair_respects_equality g _ _ _ _ iterate_multiplicity_resolution_2
      (ideal_sheaf_dual_reaches_stabilization hinv T (restrict_to_bounded_dim T A)).symm hc
    have valid_triple_2 : ideal_sheaf_list_equivalence.valid_triple
        (update_resolution_data T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A))
          ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).ideal (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).length) T.mult) :=
      ideal_power_membership_under_dim_bound hG hinv hspec hT hdim
    have h_valid_triple : ideal_sheaf_list_equivalence.valid_triple
        (update_resolution_data T' (resolve_multiplicity_sequence hinv T' (restrict_to_bounded_dim T' A))
          ((resolve_multiplicity_sequence hinv T' (restrict_to_bounded_dim T' A)).ideal
            (resolve_multiplicity_sequence hinv T' (restrict_to_bounded_dim T' A)).length) T'.mult) :=
      ideal_power_membership_under_dim_bound hG hinv hspec hT' dim_formula
    have hIP := morphism_property_from_compatible_pair hinv hG.boundary_theory_cls n A
      T T' g hT hbc (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)) (resolve_multiplicity_sequence hinv T' (restrict_to_bounded_dim T' A)) c h_nonzero_conductor
      ideal_comap_eq_3 h_equiv_boundary valid_triple_2 h_valid_triple
    obtain ⟨cc⟩ := hIP.lift_implies_morphism_exists
    rw [ideal_sheaf_final_eq_projection hinv T (restrict_to_bounded_dim T A) type_nonempty, ideal_sheaf_final_eq_projection hinv T' (restrict_to_bounded_dim T' A) h_extension,
      flip_eq_composition hinv T A, flip_eq_composition hinv T' A]
    exact lift_preserves_relation_diff_field g (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)) (next_step_data hinv T A)
      (resolve_multiplicity_sequence hinv T' (restrict_to_bounded_dim T' A)) (next_step_data hinv T' A) hinv c
      (covering_data_ideal_sheaf_smooth_resolution.tomatrix_step_function_data_structure cc)

theorem morphism_property_for_field_fiber (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (n : ℕ)
    (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B)
    (T : torsion_data.{u}) (hT : T.good_hypotheses) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : torsion_data.equivalent_non_top E' (T.boundary.map fun D => D.comap g))
    (hT' : (torsion_data.mk k' Y q (T.ideal.comap g) T.mult E').good_hypotheses)
    (dim_formula : (torsion_data.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n)
    (hbc : smoothness_data_bundle hinv A n T g k' q) :
    stratification_lift g
      (resolution_main_result hinv (torsion_data.mk k' Y q (T.ideal.comap g) T.mult E')
        (restrict_to_bounded_dim (torsion_data.mk k' Y q (T.ideal.comap g) T.mult E') A)).toblowup_sequence
      (resolution_main_result hinv T (restrict_to_bounded_dim T A)).toblowup_sequence :=
  morphism_property_under_matching_conditions hG hinv n A B hspec T
    (torsion_data.mk k' Y q (T.ideal.comap g) T.mult E') g hT hT' hdim dim_formula rfl rfl hE hbc

theorem morphism_property_for_transformed_tower (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (n : ℕ) (A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : full_inductive_property (fun d => d ≤ n) A B)
    (T : torsion_data.{u}) (hT : T.good_hypotheses) (hdim : T.dim ≤ n)
    {Y : Scheme.{u}} (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (E' : List Y.IdealSheafData)
    (hE : torsion_data.equivalent_non_top E' (T.boundary.map fun D => D.comap g))
    (hT' : ((T.pullback_of_structure Y k' q g).set_boundary E').good_hypotheses)
    (dim_formula : ((T.pullback_of_structure Y k' q g).set_boundary E').dim ≤ n)
    (hbc : smoothness_data_bundle hinv A n T g k' q) :
    stratification_lift g
      (resolution_main_result hinv ((T.pullback_of_structure Y k' q g).set_boundary E')
        (restrict_to_bounded_dim ((T.pullback_of_structure Y k' q g).set_boundary E') A)).toblowup_sequence
      (resolution_main_result hinv T (restrict_to_bounded_dim T A)).toblowup_sequence := by
  have iterated_tower_bounds_3 : (torsion_data.mk k' Y q (T.ideal.comap g) T.mult E').good_hypotheses := hT'
  have h_endomorphism_preserves_filtration : (torsion_data.mk k' Y q (T.ideal.comap g) T.mult E').dim ≤ n := dim_formula
  exact morphism_property_for_field_fiber hG hinv n A B hspec T hT hdim k' q g E' hE iterated_tower_bounds_3 h_endomorphism_preserves_filtration hbc

end ideal_sheaf_smooth_resolution

end
