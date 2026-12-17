import Mathlib
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.scheme_cover_splicing
import Background.boundary_pair_structure
import Background.ideal_sheaf_global_bound
import Background.ideal_closure_equivalence
import Background.mmp_flip_certificate
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_comap
import Background.ideal_sheaf_validity
import Background.iterated_comap_ideal_sheaf
import Background.scaled_tower_valuation
import Background.ideal_sheaf_cover_invariants
import Background.monomial_ideal_ordering
import Background.ideal_sheaf_construction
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

theorem blowup_sequence.empty_boundary_towers_equivalent {X : Scheme.{u}} (B B' : blowup_sequence X)
    (h : B.length = 0) (h' : B'.length = 0) : B.filtration_isomorphic B' := by
  have hl : (scheme_tower.to_diagram B).length = 0 := by
    rw [scheme_tower.to_diagram_length]; exact h
  have hl' : (scheme_tower.to_diagram B').length = 0 := by
    rw [scheme_tower.to_diagram_length]; exact h'
  have hz : ∀ i : ℕ, i ≤ (scheme_tower.to_diagram B).length → i = 0 := by
    intro i hi
    rw [hl] at hi
    exact Nat.le_zero.mp hi
  have h_forall_p_refl : ∀ p : (scheme_tower.to_diagram B).obj 0 = (scheme_tower.to_diagram B).obj 0,
      eqToIso p = Iso.refl ((scheme_tower.to_diagram B).obj 0) := fun _ => rfl
  have diagram_obj_eq : ∀ p : (scheme_tower.to_diagram B').obj 0 = (scheme_tower.to_diagram B').obj 0,
      eqToIso p = Iso.refl ((scheme_tower.to_diagram B').obj 0) := fun _ => rfl
  have key : (scheme_tower.to_diagram B).to_sphereLike.filtration_isomorphic (scheme_tower.to_diagram B').to_sphereLike := by
    refine scheme_tower.diagram_isomorphism_implies_equivalence (scheme_tower.to_diagram B) (scheme_tower.to_diagram B')
      (by rw [hl, hl'])
      (fun i hi => eqToIso (congrArg (scheme_tower.to_diagram B).obj (hz i hi)) ≪≫
        (scheme_tower.to_diagram B).isoZero ≪≫ (scheme_tower.to_diagram B').isoZero.symm ≪≫
          eqToIso (congrArg (scheme_tower.to_diagram B').obj (hz i hi).symm)) ?_ ?_ ?_
    · simp only [h_forall_p_refl, diagram_obj_eq, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc,
        Category.id_comp, Category.comp_id, Iso.inv_hom_id]
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
    · intro i hi
      exact absurd hi (by rw [hl]; exact Nat.not_lt_zero i)
  exact ((scheme_tower.chain_membership_witness B).symm.trans key).trans (scheme_tower.chain_membership_witness B')

theorem deformation_data_ideal_sheaf_smooth_resolution.equal_data_implies_tower_ordering {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d d' : deformation_data_ideal_sheaf_smooth_resolution p I m E) (h : d = d') :
    d.to_ideal_sheaf_data.toblowup_sequence.filtration_isomorphic d'.to_ideal_sheaf_data.toblowup_sequence := by
  subst h
  exact blowup_sequence.filtration_isomorphic_to_self _

theorem reconstructed_data_tower_ordering (f : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (T : torsion_data.{u})
    (p : T.scheme ⟶ Spec (CommRingCat.of T.base)) (I : T.scheme.IdealSheafData) (m : ℕ)
    (E : List T.scheme.IdealSheafData) (hp : p = T.stratum_inclusion) (hI : I = T.ideal)
    (hm : m = T.mult) (hE : E = T.boundary) :
    (f { base := T.base, instField := T.instField, scheme := T.scheme, stratum_inclusion := p,
          ideal := I, mult := m, boundary := E }).toblowup_sequence.filtration_isomorphic (f T).toblowup_sequence := by
  subst hp
  subst hI
  subst hm
  subst hE
  exact blowup_sequence.filtration_isomorphic_to_self _

theorem tower_with_ideal_data.top_index_multiplicity_is_top {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : tower_with_ideal_data p N μ E) (i : ℕ) :
    s.iterated_comap_with_power ⊤ μ i = ⊤ := by
  induction i with
  | zero =>
      rw [tower_with_ideal_data.iterated_comap_with_power_zero]
      simp
  | succ n ih =>
      rw [tower_with_ideal_data.iterated_comap_with_power_succ, ih, Nat.sub_self, pow_zero, mul_one]
      simp

private theorem char_ideal_empty_merge {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : ideal_sheaf_data_compat_class.{u}) (ht : 0 < t.length)
    (h : ideal_sheaf_vanishing_set (t.ideal t.length) m = ∅) :
    ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal (s.build_combined_tower t hinv).length) m = ∅ := by
  have hlen : (s.build_combined_tower t hinv).length = s.length + t.length :=
    deformation_data_ideal_sheaf_smooth_resolution.concat_length_eq s t hinv
  rw [hlen, deformation_data_ideal_sheaf_smooth_resolution.ideal_at_boundary_index s t hinv ht]
  exact empty_ideal_comap_eq _ _ _ h

theorem truncated_stratification_ordering (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (h_nat_degree_bound_2 : certificate_structure hinv) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (hE : T.boundary = [])
    (add_order_eq_n : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) :
    (resolution_main_result hinv T (restrict_to_bounded_dim T A)).toblowup_sequence.filtration_isomorphic (A T).toblowup_sequence := by
  by_cases hcs : ideal_sheaf_vanishing_set T.ideal T.mult = ∅
  · exact blowup_sequence.empty_boundary_towers_equivalent _ _
      (flip_length_zero hinv T A hcs)
      (hspec.h_valid_tower T hT hdim add_order_eq_n hcs)
  · obtain ⟨x₁, hx₁⟩ : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    have : Nonempty ↥T.scheme := ⟨x₁⟩
    obtain ⟨x₀, hx₀⟩ := sup_attained T.ideal add_order_eq_n
    have hmax : global_bound_of_ideal_sheaf T.ideal = T.mult := by
      refine le_antisymm ?_ ?_
      · have h := add_order_eq_n x₀
        rw [hx₀] at h
        exact_mod_cast h
      · have h1 : (T.mult : ℕ∞) ≤ ideal_sheaf_order T.ideal x₁ := hx₁
        have h2 := pointwise_le_sup T.ideal add_order_eq_n x₁
        have h3 : (T.mult : ℕ∞) ≤ ((global_bound_of_ideal_sheaf T.ideal : ℕ) : ℕ∞) := le_trans h1 h2
        exact_mod_cast h3
    have j_squared_eq_neg_one : ideal_sheaf_data_from_section T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)
        = T.ideal :=
      hG.second_ideal_trivial_boundary T hT hE
    have hμ0 : section_multiplicity_bound T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)
        = T.mult := by
      have h := congrArg (fun N => global_bound_of_ideal_sheaf N) j_squared_eq_neg_one
      exact h.trans hmax
    have hmem : ((section_multiplicity_bound T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) : ℕ) : ℕ∞)
        ≤ ideal_sheaf_order (ideal_sheaf_data_from_section T
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)) x₁ := by
      rw [hμ0, j_squared_eq_neg_one]
      exact hx₁
    have hcont : mult_bound_nonempty_condition T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) :=
      ⟨le_of_eq hμ0.symm, ⟨x₁, hmem⟩⟩
    have hlt := degree_decreases_under_inverse hG hinv hspec hT hdim
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) hcont
    rw [hμ0] at hlt
    have hnot : ¬ mult_bound_nonempty_condition T (canonical_recursive_step hinv T (restrict_to_bounded_dim T A)
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : T.mult ≤ section_multiplicity_bound T (canonical_recursive_step hinv T (restrict_to_bounded_dim T A)
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)) := hc.1
      omega
    have house_zero_eq_zero_house_function_and_theta_polynomials : iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) 0
        = trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary := by
      simp only [iterate_resolution_sequence]
    have h_mult_bound_condition : ∀ j : ℕ, mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) j) →
        iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) (j + 1)
          = canonical_recursive_step hinv T (restrict_to_bounded_dim T A) (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) j) := by
      intro j hj
      simp only [iterate_resolution_sequence]
      split_ifs with h
      · rfl
      · exact absurd hj h
    have h_no_mult_bound : ∀ j : ℕ, ¬ mult_bound_nonempty_condition T (iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) j) →
        iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) (j + 1) = iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) j := by
      intro j hj
      simp only [iterate_resolution_sequence]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have h_iterate_succ : ∀ j : ℕ, iterate_resolution_sequence hinv T (restrict_to_bounded_dim T A) (j + 1)
        = canonical_recursive_step hinv T (restrict_to_bounded_dim T A)
            (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) := by
      intro j
      induction j with
      | zero =>
          rw [h_mult_bound_condition 0 (by rw [house_zero_eq_zero_house_function_and_theta_polynomials]; exact hcont), house_zero_eq_zero_house_function_and_theta_polynomials]
      | succ j ih =>
          rw [h_no_mult_bound (j + 1) (by rw [ih]; exact hnot), ih]
    have h_resolve_stab : resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)
        = canonical_recursive_step hinv T (restrict_to_bounded_dim T A)
            (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) := by
      simp only [resolve_to_stabilization]
      exact h_iterate_succ _
    have inverse_compat := inverse_map_compatibility hG hinv hspec hT hdim
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) hcont
    have h_t1_pos : 0 < (construct_terminal_boundary_sequence hG hspec hT hdim
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) hcont).length := by
      rw [terminal_sequence_length_matches hG hspec hT hdim _ hcont]
      exact chain_length_positive hG hspec hT hdim _ hcont
    have hcong : ∀ (Y : Scheme.{u}) (d : scheme_tower Y) (I₁ I₂ : Y.IdealSheafData) (m₁ m₂ j : ℕ),
        I₁ = I₂ → m₁ = m₂ → d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₁ m₁ j = d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₂ m₂ j := by
      intro Y d I₁ I₂ m₁ m₂ j h1 h2
      rw [h1, h2]
    have h_bounded_dep_6 : ∀ (Y : Scheme.{u}) (shifted_vector_descent_approximation_framework : Y.IdealSheafData) (m₁ m₂ : ℕ), m₁ = m₂ →
        ideal_sheaf_vanishing_set shifted_vector_descent_approximation_framework m₁ = ∅ → ideal_sheaf_vanishing_set shifted_vector_descent_approximation_framework m₂ = ∅ := by
      intro Y shifted_vector_descent_approximation_framework m₁ m₂ h hh
      subst h
      exact hh
    have hTop : (extend_by_fiber_data T
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)).good_hypotheses :=
      fiber_extension_valid hG hT _ hcont
    have h_extend_fiber_2 : (extend_by_fiber_data T
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)).dim ≤ n :=
      le_trans (extension_dim_bounded hG hT _ _ _) hdim
    have h_extend_fiber : (extend_by_fiber_data T
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)).multiplicity_bound_torsion_data_pullback_tower := by
      rw [torsion_data.multiplicity_bound_torsion_data_pullback_tower.eq_def]
      intro x
      exact fiber_dim_le_multiplicity hG hT
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) x
    have h_terminal_ideal_top : tower_with_ideal_data.terminal_ideal_is_top
        (A (extend_by_fiber_data T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))) :=
      hspec.ideal_sheaf_construction_has_property _ hTop h_extend_fiber_2 h_extend_fiber
    have h_aux_6 : ideal_sheaf_vanishing_set
        ((A (extend_by_fiber_data T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))).ideal
          (A (extend_by_fiber_data T
            (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))).length) T.mult = ∅ := by
      have h := (tower_with_ideal_data.terminal_ideal_is_top_iff _).mp h_terminal_ideal_top
      rw [tower_with_ideal_data.terminal_ideal_unfold] at h
      exact h_bounded_dep_6 _ _ _ _ hμ0 h
    have fiber_product_construction : (construct_terminal_boundary_sequence hG hspec hT hdim
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) hcont).ideal
        (construct_terminal_boundary_sequence hG hspec hT hdim
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) hcont).length
        = (A (extend_by_fiber_data T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))).ideal
          (A (extend_by_fiber_data T
            (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))).length := by
      have h1 := deformation_data_ideal_sheaf_smooth_resolution.chain_ideal_extraction
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
          (A (extend_by_fiber_data T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))))
        (A (extend_by_fiber_data T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))).length
        (le_of_eq (deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved _).symm)
      have h2 := deformation_data_ideal_sheaf_smooth_resolution.ideal_preserved
        (A (extend_by_fiber_data T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)))
        (A (extend_by_fiber_data T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))).length
      have h3 := hcong _
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
          (A (extend_by_fiber_data T
            (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)))).toscheme_tower
        ((trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).ideal
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).length)
        (ideal_sheaf_data_from_section T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))
        T.mult (section_multiplicity_bound T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))
        (A (extend_by_fiber_data T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))).length
        j_squared_eq_neg_one.symm hμ0.symm
      exact h3.trans (h1.trans h2)
    have wronskian_valuation_bounds_2 : ideal_sheaf_vanishing_set ((construct_terminal_boundary_sequence hG hspec hT hdim
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) hcont).ideal
        (construct_terminal_boundary_sequence hG hspec hT hdim
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) hcont).length) T.mult = ∅ := by
      rw [fiber_product_construction]
      exact h_aux_6
    have term_tkluxt : ideal_sheaf_vanishing_set ((canonical_recursive_step hinv T (restrict_to_bounded_dim T A)
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)).ideal
        (canonical_recursive_step hinv T (restrict_to_bounded_dim T A)
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)).length) T.mult = ∅ := by
      rw [inverse_compat]
      exact char_ideal_empty_merge _ _ hinv h_t1_pos wronskian_valuation_bounds_2
    have h_ideal_sheaf : ∀ (Y : Scheme.{u}) (N : Y.IdealSheafData),
        bound_on_set_of_ideal_sheaf N (∅ : Set ↥Y) = 0 := by
      intro Y N
      rw [bound_on_set_of_ideal_sheaf.eq_def]
      simp
    have not_ideal_power : ¬ ideal_power_nontrivial T (canonical_recursive_step hinv T (restrict_to_bounded_dim T A)
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)) := by
      intro hc
      have h1 : 1 ≤ bound_on_set_of_ideal_sheaf
          (ideal_sheaf_data_from_section T (canonical_recursive_step hinv T (restrict_to_bounded_dim T A)
            (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)))
          (ideal_sheaf_vanishing_set ((canonical_recursive_step hinv T (restrict_to_bounded_dim T A)
            (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)).ideal
            (canonical_recursive_step hinv T (restrict_to_bounded_dim T A)
              (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)).length) T.mult) := hc
      rw [term_tkluxt, h_ideal_sheaf] at h1
      omega
    have ideal_pow_trivial_neg : ¬ ideal_power_nontrivial T (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) := by
      rw [h_resolve_stab]
      exact not_ideal_power
    have h_deformation_prop : ∀ (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (j : ℕ),
        ¬ ideal_power_nontrivial T (iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) s j) →
        iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) s (j + 1)
          = iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) s j := by
      intro s j hj
      simp only [iterate_multiplicity_resolution]
      split_ifs with h
      · exact absurd h hj
      · rfl
    have hp2 : ∀ j : ℕ, iterate_multiplicity_resolution hinv T (restrict_to_bounded_dim T A) (resolve_to_stabilization hinv T (restrict_to_bounded_dim T A)) j
        = resolve_to_stabilization hinv T (restrict_to_bounded_dim T A) := by
      intro j
      induction j with
      | zero => simp only [iterate_multiplicity_resolution]
      | succ j ih =>
          rw [h_deformation_prop _ j (by rw [ih]; exact ideal_pow_trivial_neg), ih]
    have h_resolve_eq_stabilize : resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A) = resolve_to_stabilization hinv T (restrict_to_bounded_dim T A) := by
      simp only [resolve_multiplicity_sequence]
      exact hp2 _
    have field_descent_to_valuation : ideal_sheaf_vanishing_set ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).ideal
        (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).length) T.mult = ∅ := by
      rw [h_resolve_eq_stabilize, h_resolve_stab]
      exact term_tkluxt
    have next_step_len_zero : (next_step_data hinv T A).length = 0 := by
      show (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
        (resolve_structure_from_data hinv (next_step_ideal_sheaf_smooth_resolution hinv T A))).length = 0
      rw [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved]
      exact h_nat_degree_bound_2.h_valid_tower _
        (ideal_power_membership_under_dim_bound hG hinv hspec hT hdim) field_descent_to_valuation
    have hAlg : resolution_main_result hinv T (restrict_to_bounded_dim T A)
        = (final_resolution_with_inversion hinv T (restrict_to_bounded_dim T A)).to_ideal_sheaf_data := by
      unfold resolution_main_result
      rw [if_neg hcs]
    rw [hAlg]
    have e1 : ((final_resolution_with_inversion hinv T (restrict_to_bounded_dim T A)).to_ideal_sheaf_data).toblowup_sequence.filtration_isomorphic
        ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).to_ideal_sheaf_data).toblowup_sequence := by
      rw [flip_eq_composition hinv T A]
      exact deformation_data_ideal_sheaf_smooth_resolution.zero_length_tower _ _ hinv next_step_len_zero
    have e2 : ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).to_ideal_sheaf_data).toblowup_sequence.filtration_isomorphic
        ((construct_terminal_boundary_sequence hG hspec hT hdim
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)
          hcont).to_ideal_sheaf_data).toblowup_sequence := by
      rw [h_resolve_eq_stabilize, h_resolve_stab, inverse_compat]
      exact deformation_data_ideal_sheaf_smooth_resolution.terminal_tower T.stratum_inclusion T.ideal T.mult T.boundary _ hinv
    have eval_rename_sum_inr_eq_aeval_map : ((construct_terminal_boundary_sequence hG hspec hT hdim
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)
          hcont).to_ideal_sheaf_data).toblowup_sequence.filtration_isomorphic
        (A (extend_by_fiber_data T
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))).toblowup_sequence := by
      simp only [construct_terminal_boundary_sequence, scheme_tower.tow_eq_target,
        deformation_data_ideal_sheaf_smooth_resolution.tower_of_transform_eq_original]
      exact scheme_tower.chain_membership_witness _
    have bounded_rational_projection_with_lifting_main_implication_chains : (A (extend_by_fiber_data T
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))).toblowup_sequence.filtration_isomorphic
        (A T).toblowup_sequence :=
      reconstructed_data_tower_ordering A T
        ((trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).proj
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).length ≫ T.stratum_inclusion)
        (ideal_sheaf_data_from_section T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))
        (section_multiplicity_bound T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary))
        ((trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).boundary
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).length)
        (by rw [trivial_tower_proj_identity, Category.id_comp]) j_squared_eq_neg_one hμ0 rfl
    exact e1.trans (e2.trans (eval_rename_sum_inr_eq_aeval_map.trans bounded_rational_projection_with_lifting_main_implication_chains))

end ideal_sheaf_smooth_resolution

end
