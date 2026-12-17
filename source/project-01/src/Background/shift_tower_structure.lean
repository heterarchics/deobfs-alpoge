import Mathlib
import Background.blowup_factorization
import Background.stalk_ideal_germ
import Background.closed_immersion_pullback
import Background.ideal_sheaf_conditions_2
import Background.ideal_sheaf_cover_invariants
import Background.irreducible_decomp_ideal_sheaf
import Background.pullback_torsion_data
import Background.monomial_ideal_ordering
import Background.boundary_ideal_tower_data
import Background.ideal_sheaf_local_span
import Background.toric_chart_extension
import Background.ideal_sheaf_boundary
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def shift_tower_structure (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) : torsion_data.{u} :=
  @torsion_data.mk T.base T.instField (s.obj s.length)
    (s.proj s.length ≫ T.stratum_inclusion) (s.ideal s.length) T.mult (s.boundary s.length)

@[simp]
theorem shift_preserves_base (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    (shift_tower_structure T s).base = T.base := rfl

@[simp]
theorem shift_scheme_is_terminal (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    (shift_tower_structure T s).scheme = s.obj s.length := rfl

@[simp]
theorem shift_structure_map (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    (shift_tower_structure T s).stratum_inclusion = s.proj s.length ≫ T.stratum_inclusion := rfl

@[simp]
theorem shift_ideal_is_terminal (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    (shift_tower_structure T s).ideal = s.ideal s.length := rfl

@[simp]
theorem shift_preserves_mult (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    (shift_tower_structure T s).mult = T.mult := rfl

@[simp]
theorem shift_boundary_is_terminal (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    (shift_tower_structure T s).boundary = s.boundary s.length := rfl

noncomputable abbrev truncation_tower (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u}) (n : ℕ) :
    deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary :=
  deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
    (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) n

noncomputable abbrev tower_length_ideal_sheaf_smooth_resolution (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u}) : ℕ :=
  minimal_termination_step hinv T.stratum_inclusion T.ideal T.mult T.boundary

theorem shift_ideal_nonzero (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (h : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition s) :
    minimal_cover_size (shift_tower_structure T s).ideal (shift_tower_structure T s).mult
      (shift_tower_structure T s).boundary ≠ 0 := by
  intro h0
  have hc : refined_ideal_sheaf (s.ideal s.length) T.mult (s.boundary s.length) = ⊤ :=
    zero_count_implies_top_ideal (s.ideal s.length) T.mult (s.boundary s.length) h0
  exact h.1 hc

theorem nonzero_ideal_mult_boundary_implies_valid (h_boundary_class : boundary_theory_class.{u})
    (T : torsion_data.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hs : ideal_sheaf_list_equivalence.valid_triple (shift_tower_structure T s))
    (h : minimal_cover_size (shift_tower_structure T s).ideal (shift_tower_structure T s).mult
      (shift_tower_structure T s).boundary ≠ 0) :
    deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition s :=
  boundary_construction_properties_ideal_sheaf_smooth_resolution_2 h_boundary_class hs h

private theorem expand_at_length_reconstructs_tower (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) (n : ℕ) (hn : s.length = n) :
    shift_tower_structure T s =
      @torsion_data.mk T.base T.instField (s.obj n) (s.proj n ≫ T.stratum_inclusion) (s.ideal n) T.mult
        (s.boundary n) := by
  subst hn
  rfl

private theorem tower_eq_of_scheme_eq {k : Type u} [inst_field : Field k] {A B : Scheme.{u}}
    (hAB : A = B) (q : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData) :
    @torsion_data.mk k inst_field A (eqToHom hAB ≫ q) (J.comap (eqToHom hAB)) m
        (List.map (fun D => D.comap (eqToHom hAB)) E) =
      @torsion_data.mk k inst_field B q J m E := by
  subst hAB
  refine torsion_data.eq_iff_tendsto_zero _ _ ?_ ?_ ?_ <;> simp

private theorem inverse_of_invalid_is_identity {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (h : ¬ deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition s) :
    deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv s = s := by
  unfold deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance
  rw [dif_neg h]

private theorem inverse_preserves_validity
    (h_boundary_class : boundary_theory_class.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (hs : ideal_sheaf_list_equivalence.valid_triple (shift_tower_structure T s)) :
    ideal_sheaf_list_equivalence.valid_triple
      (shift_tower_structure T (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv s)) := by
  by_cases reduce_polynomial_identity_to_S : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition s
  · have hlen := deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_length hinv s reduce_polynomial_identity_to_S
    have hobj := deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_obj_last hinv s reduce_polynomial_identity_to_S
    have h_ideal_vanishes := deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_ideal_last hinv s reduce_polynomial_identity_to_S
    have imag_part_bound := deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_boundary_last hinv s reduce_polynomial_identity_to_S
    have h_vf_bound := deformation_data_ideal_sheaf_smooth_resolution.extend_one_proj_eq hinv s reduce_polynomial_identity_to_S
    have exists_orthogonal_nilpotent_element := shift_ideal_nonzero T s reduce_polynomial_identity_to_S
    have key : shift_tower_structure T (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv s) =
        admissible_chart_construction (shift_tower_structure T s) := by
      rw [expand_at_length_reconstructs_tower T (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv s) (s.length + 1)
          hlen, h_vf_bound, h_ideal_vanishes, imag_part_bound]
      simp only [Category.assoc]
      exact tower_eq_of_scheme_eq hobj _ _ _ _
    rw [key]
    exact nonvanishing_discriminant_implies_valid_structure h_boundary_class hs exists_orthogonal_nilpotent_element
  · rw [inverse_of_invalid_is_identity hinv s reduce_polynomial_identity_to_S]
    exact hs

theorem step_preserves_validity
    (h_boundary_class : boundary_theory_class.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (hT : ideal_sheaf_list_equivalence.valid_triple T) (n : ℕ) :
    ideal_sheaf_list_equivalence.valid_triple (shift_tower_structure T (truncation_tower hinv T n)) := by
  induction n with
  | zero =>
    have h0 : truncation_tower hinv T 0 =
        trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary :=
      deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate_zero hinv _
    rw [h0]
    have valuation_subring_integral : shift_tower_structure T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) = T := by
      rw [expand_at_length_reconstructs_tower T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) 0
        (trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2 T.stratum_inclusion T.ideal T.mult T.boundary)]
      exact torsion_data.eq_iff_tendsto_zero T.scheme T.mult (Category.id_comp T.stratum_inclusion)
        (trivial_tower_ideal_eq_I T.stratum_inclusion T.ideal T.mult T.boundary 0)
        (trivial_tower_boundary_eq_E T.stratum_inclusion T.ideal T.mult T.boundary 0)
    rw [valuation_subring_integral]
    exact hT
  | succ n ih =>
    have reduce_polynomial_identity_to_S : truncation_tower hinv T (n + 1) =
        deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv (truncation_tower hinv T n) :=
      deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence hinv _ n
    rw [reduce_polynomial_identity_to_S]
    exact inverse_preserves_validity h_boundary_class hinv T
      (truncation_tower hinv T n) ih

theorem step_below_bound_has_nonzero_boundary (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (n : ℕ) (hn : n < tower_length_ideal_sheaf_smooth_resolution hinv T) :
    minimal_cover_size (shift_tower_structure T (truncation_tower hinv T n)).ideal
        (shift_tower_structure T (truncation_tower hinv T n)).mult
        (shift_tower_structure T (truncation_tower hinv T n)).boundary ≠ 0 := by
  refine shift_ideal_nonzero T (truncation_tower hinv T n) ?_
  exact below_minimal_no_termination hinv T.stratum_inclusion T.ideal T.mult T.boundary n hn

private theorem inverse_of_valid_equals_next (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (reduce_polynomial_identity_to_S : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition s) :
    shift_tower_structure T (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv s) =
      admissible_chart_construction (shift_tower_structure T s) := by
  have hlen := deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_length hinv s reduce_polynomial_identity_to_S
  have hobj := deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_obj_last hinv s reduce_polynomial_identity_to_S
  have h_ideal_vanishes := deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_ideal_last hinv s reduce_polynomial_identity_to_S
  have imag_part_bound := deformation_data_ideal_sheaf_smooth_resolution.extend_with_inv_boundary_last hinv s reduce_polynomial_identity_to_S
  have h_vf_bound := deformation_data_ideal_sheaf_smooth_resolution.extend_one_proj_eq hinv s reduce_polynomial_identity_to_S
  simp only [shift_tower_structure]
  rw [hlen, h_ideal_vanishes, imag_part_bound, h_vf_bound]
  simp only [Category.assoc]
  exact @tower_eq_of_scheme_eq T.base T.instField _ _ hobj _ _ _ _

private theorem exists_valid_step (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (hT : ideal_sheaf_list_equivalence.valid_triple T) :
    ∃ n : ℕ, deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) n := by
  by_contra hcon
  have h_step_good : ∀ n : ℕ, deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (truncation_tower hinv T n) := by
    intro n
    by_contra hn
    exact hcon ⟨n, (deformation_data_ideal_sheaf_smooth_resolution.extend_index_condition_iff hinv
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) n).mpr hn⟩
  have hloc : ∀ n : ℕ, ideal_sheaf_list_equivalence.valid_triple
      (shift_tower_structure T (truncation_tower hinv T n)) :=
    fun n => step_preserves_validity h_boundary_class hinv T hT n
  have exists_orthogonal_nilpotent_element : ∀ n : ℕ,
      minimal_cover_size (shift_tower_structure T (truncation_tower hinv T n)).ideal
        (shift_tower_structure T (truncation_tower hinv T n)).mult
        (shift_tower_structure T (truncation_tower hinv T n)).boundary ≠ 0 :=
    fun n => shift_ideal_nonzero T (truncation_tower hinv T n) (h_step_good n)
  have hmono : ∀ n : ℕ, shift_tower_structure T (truncation_tower hinv T (n + 1)) =
      admissible_chart_construction (shift_tower_structure T (truncation_tower hinv T n)) := by
    intro n
    have is_match_at : truncation_tower hinv T (n + 1) =
        deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv (truncation_tower hinv T n) :=
      deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence hinv
        (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) n
    rw [is_match_at]
    exact inverse_of_valid_equals_next hinv T (truncation_tower hinv T n) (h_step_good n)
  have hdim : ∀ n : ℕ,
      scheme_dim (shift_tower_structure T (truncation_tower hinv T n)).scheme ≤ T.dim := by
    intro n
    induction n with
    | zero =>
      have h0 : truncation_tower hinv T 0 = trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary :=
        deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate_zero hinv
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary)
      have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : (shift_tower_structure T (truncation_tower hinv T 0)).scheme = T.scheme := by
        rw [shift_scheme_is_terminal, h0, trivial_tower_obj_is_X]
      exact le_of_eq (congrArg scheme_dim aeval_homogeneous_scalar_mul_polynomial_kernel_quotient)
    | succ n ih =>
      rw [hmono n]
      exact le_trans (constructed_scheme_dim_le_original h_boundary_class (hloc n) (exists_orthogonal_nilpotent_element n)) ih
  have h_frobenius_defect_eq : ∀ n : ℕ,
      termination_measure T.dim (shift_tower_structure T (truncation_tower hinv T (n + 1))) <
        termination_measure T.dim (shift_tower_structure T (truncation_tower hinv T n)) := by
    intro n
    have h' : minimal_cover_size (admissible_chart_construction (shift_tower_structure T (truncation_tower hinv T n))).ideal
        (admissible_chart_construction (shift_tower_structure T (truncation_tower hinv T n))).mult
        (admissible_chart_construction (shift_tower_structure T (truncation_tower hinv T n))).boundary ≠ 0 := by
      rw [← hmono n]
      exact exists_orthogonal_nilpotent_element (n + 1)
    rw [hmono n]
    exact measure_decreases_after_transform h_boundary_class (hloc n) (exists_orthogonal_nilpotent_element n) (hdim n) h'
  have main : ∀ a : Lex (ℕ × Lex (ℕ × ℕ)), Acc (· < ·) a → ∀ n : ℕ,
      termination_measure T.dim (shift_tower_structure T (truncation_tower hinv T n)) = a → False := by
    intro a ha
    induction ha with
    | intro x hx ih =>
      intro n hn
      refine ih (termination_measure T.dim
        (shift_tower_structure T (truncation_tower hinv T (n + 1)))) ?_ (n + 1) rfl
      rw [← hn]
      exact h_frobenius_defect_eq n
  exact main (termination_measure T.dim (shift_tower_structure T (truncation_tower hinv T 0)))
    (wellFounded_lt.apply _) 0 rfl

theorem final_step_boundary_is_zero (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (hT : ideal_sheaf_list_equivalence.valid_triple T) :
    minimal_cover_size (shift_tower_structure T (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T))).ideal
        (shift_tower_structure T (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T))).mult
        (shift_tower_structure T (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T))).boundary = 0 := by
  by_contra kernel_nonzero
  have h_not_good_condition := minimal_step_satisfies_predicate hinv T.stratum_inclusion T.ideal T.mult T.boundary
    (exists_valid_step h_boundary_class hinv T hT)
  have hnot := (deformation_data_ideal_sheaf_smooth_resolution.extend_index_condition_iff hinv
    (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) (tower_length_ideal_sheaf_smooth_resolution hinv T)).mp h_not_good_condition
  exact hnot (nonzero_ideal_mult_boundary_implies_valid h_boundary_class T
    (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T))
    (step_preserves_validity h_boundary_class hinv T hT
      (tower_length_ideal_sheaf_smooth_resolution hinv T)) kernel_nonzero)

theorem final_step_not_valid (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (hT : ideal_sheaf_list_equivalence.valid_triple T) :
    ¬ deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T)) := by
  intro h
  have h0 : minimal_cover_size (shift_tower_structure T (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T))).ideal
      (shift_tower_structure T (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T))).mult
      (shift_tower_structure T (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T))).boundary = 0 :=
    final_step_boundary_is_zero h_boundary_class hinv T hT
  exact shift_ideal_nonzero T
    (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T)) h h0

theorem bound_satisfies_termination_property (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (hT : ideal_sheaf_list_equivalence.valid_triple T) :
    deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) (tower_length_ideal_sheaf_smooth_resolution hinv T) := by
  refine (deformation_data_ideal_sheaf_smooth_resolution.extend_index_condition_iff hinv
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) (tower_length_ideal_sheaf_smooth_resolution hinv T)).mpr ?_
  exact final_step_not_valid h_boundary_class hinv T hT

theorem exists_termination_index (h_boundary_class : boundary_theory_class.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (hT : ideal_sheaf_list_equivalence.valid_triple T) :
    ∃ n : ℕ, deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) n :=
  ⟨tower_length_ideal_sheaf_smooth_resolution hinv T, bound_satisfies_termination_property h_boundary_class hinv T hT⟩

theorem sequence_length_equals_bound (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u}) :
    (resolve_structure_from_data hinv T).length = tower_length_ideal_sheaf_smooth_resolution hinv T := by
  rw [resolve_structure_unfold, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq, canonical_extension_length]

theorem empty_ideal_gives_empty_sequence (hinv : ideal_sheaf_data_compat_class.{u}) :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ideal_sheaf_vanishing_set T.ideal T.mult = ∅ → (resolve_structure_from_data hinv T).length = 0 := by
  intro T hT hcs
  have exists_orthogonal_nilpotent_element : minimal_cover_size T.ideal T.mult T.boundary = 0 :=
    obstruction_zero_from_empty_vanishing_locus hT.valid hcs
  have valuation_subring_integral : shift_tower_structure T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) = T := by
    rw [expand_at_length_reconstructs_tower T (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) 0
      (trivial_tower_length_zero_ideal_sheaf_smooth_resolution_2 T.stratum_inclusion T.ideal T.mult T.boundary)]
    exact torsion_data.eq_iff_tendsto_zero T.scheme T.mult (Category.id_comp T.stratum_inclusion)
      (trivial_tower_ideal_eq_I T.stratum_inclusion T.ideal T.mult T.boundary 0)
      (trivial_tower_boundary_eq_E T.stratum_inclusion T.ideal T.mult T.boundary 0)
  have hns : ¬ deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) := by
    intro reduce_polynomial_identity_to_S
    have h := shift_ideal_nonzero T
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) reduce_polynomial_identity_to_S
    rw [valuation_subring_integral] at h
    exact h exists_orthogonal_nilpotent_element
  have house_zero_eq_zero_house_function_and_theta_polynomials : deformation_data_ideal_sheaf_smooth_resolution.minimal_index hinv
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) = 0 :=
    deformation_data_ideal_sheaf_smooth_resolution.minimal_index_zero_if_not_special hinv
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) hns
  rw [sequence_length_equals_bound]
  exact (bound_eq_minimal_index hinv T.stratum_inclusion T.ideal T.mult T.boundary).trans house_zero_eq_zero_house_function_and_theta_polynomials

theorem sequence_satisfies_property (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      tower_with_ideal_data.terminal_ideal_is_top (resolve_structure_from_data hinv T) := by
  intro T hT
  have h_nat_degree_bound_3 : ideal_sheaf_list_equivalence.valid_triple
      (shift_tower_structure T (truncation_tower hinv T (tower_length_ideal_sheaf_smooth_resolution hinv T))) :=
    step_preserves_validity h_boundary_class hinv T hT (tower_length_ideal_sheaf_smooth_resolution hinv T)
  have house_zero_eq_zero_house_function_and_theta_polynomials := final_step_boundary_is_zero h_boundary_class hinv T hT
  have hcs := vanishing_locus_empty_when_obstruction_zero h_boundary_class h_nat_degree_bound_3 house_zero_eq_zero_house_function_and_theta_polynomials
  refine (tower_with_ideal_data.terminal_ideal_is_top_iff _).mpr ?_
  rw [resolve_structure_unfold, deformation_data_ideal_sheaf_smooth_resolution.lift_preserves_field]
  exact hcs

private theorem ideal_sheaf_support_nonempty_comap_eq {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (left_kernel_of_one_minus_eps : (J.support : Set ↥B).Nonempty) :
    ((J.comap (eqToHom h)).support : Set ↥A).Nonempty := by
  subst h
  obtain ⟨x, hx⟩ := left_kernel_of_one_minus_eps
  exact ⟨x, Scheme.IdealSheafData.comap_support_iff.mpr (by simpa using hx)⟩

theorem center_support_nonempty (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i < (resolve_structure_from_data hinv T).length,
        (((resolve_structure_from_data hinv T).center i).support :
          Set ↥((resolve_structure_from_data hinv T).blowup_sequence_term i)).Nonempty := by
  intro T hT i hi
  rw [sequence_length_equals_bound] at hi
  have hlen : i < minimal_termination_step hinv T.stratum_inclusion T.ideal T.mult T.boundary := hi
  have hs := step_preserves_validity h_boundary_class hinv T hT i
  have exists_orthogonal_nilpotent_element := step_below_bound_has_nonzero_boundary hinv T i hlen
  have kernel_nonzero : ((refined_ideal_sheaf (shift_tower_structure T (truncation_tower hinv T i)).ideal
      (shift_tower_structure T (truncation_tower hinv T i)).mult
      (shift_tower_structure T (truncation_tower hinv T i)).boundary).support :
      Set ↥(shift_tower_structure T (truncation_tower hinv T i)).scheme).Nonempty := by
    rw [support_equals_target_locus h_boundary_class hs exists_orthogonal_nilpotent_element]
    exact target_locus_nonempty h_boundary_class hs exists_orthogonal_nilpotent_element
  have hsupp : ((deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf (truncation_tower hinv T i)).support :
      Set ↥((truncation_tower hinv T i).obj (truncation_tower hinv T i).length)).Nonempty := kernel_nonzero
  rw [resolve_structure_unfold, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq,
    center_eq_comap_of_lt hinv T.stratum_inclusion T.ideal T.mult T.boundary i hlen]
  exact ideal_sheaf_support_nonempty_comap_eq
    (canonical_extension_obj_at_n hinv T.stratum_inclusion T.ideal T.mult T.boundary i (Nat.le_of_lt hlen))
    (deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf (truncation_tower hinv T i)) hsupp

private theorem center_support_subset_boundary_union (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (hT : ideal_sheaf_list_equivalence.valid_triple T) (i : ℕ) (hi : i < tower_length_ideal_sheaf_smooth_resolution hinv T) :
    ((deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf (truncation_tower hinv T i)).support :
        Set ↥((truncation_tower hinv T i).obj (truncation_tower hinv T i).length)) ⊆
      ⋃ D ∈ (truncation_tower hinv T i).boundary (truncation_tower hinv T i).length,
        ((D.support : Set ↥((truncation_tower hinv T i).obj (truncation_tower hinv T i).length))) :=
  support_subset_union_boundary_supports h_boundary_class
    (step_preserves_validity h_boundary_class hinv T hT i)
    (step_below_bound_has_nonzero_boundary hinv T i hi)

theorem center_support_subset_target (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i < (resolve_structure_from_data hinv T).length,
        ↑((resolve_structure_from_data hinv T).center i).support ⊆
          tower_with_ideal_data.boundary_support_union (resolve_structure_from_data hinv T) i := by
  intro T hT i hi
  have epsilon_bound_v2 : i < tower_length_ideal_sheaf_smooth_resolution hinv T := by
    rwa [sequence_length_equals_bound] at hi
  have commute_bound := center_eq_comap_of_lt hinv T.stratum_inclusion T.ideal T.mult T.boundary i epsilon_bound_v2
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := boundary_of_extended_chain_ideal_sheaf_smooth_resolution hinv T.stratum_inclusion T.ideal T.mult T.boundary i (Nat.le_of_lt epsilon_bound_v2)
  rw [resolve_structure_unfold]
  intro x hx
  rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq, commute_bound] at hx
  refine (tower_with_ideal_data.mem_boundary_support_iff _ _ _).mpr ?_
  rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq, homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
  obtain ⟨D, hD, hxD⟩ :=
    Set.mem_iUnion₂.mp
      (center_support_subset_boundary_union h_boundary_class hinv T hT i epsilon_bound_v2
        (Scheme.IdealSheafData.comap_support_iff.mp hx))
  exact ⟨_, List.mem_map.mpr ⟨D, hD, rfl⟩, Scheme.IdealSheafData.comap_support_iff.mpr hxD⟩

private theorem center_eq_constructed_from_ideal_boundary {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    deformation_data_ideal_sheaf_smooth_resolution.diagram_step_ideal_sheaf d =
      refined_ideal_sheaf (d.ideal d.length) m (d.boundary d.length) := rfl

private theorem center_comap_eq_comap_center {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (m : ℕ) (E : List Y.IdealSheafData) :
    refined_ideal_sheaf (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      (refined_ideal_sheaf J m E).comap (eqToHom h) := by
  subst h
  simp

theorem center_eq_constructed (boundary_theory_2 : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i < (resolve_structure_from_data hinv T).length,
        (resolve_structure_from_data hinv T).center i =
          refined_ideal_sheaf ((resolve_structure_from_data hinv T).ideal i) T.mult
            ((resolve_structure_from_data hinv T).boundary i) := by
  intro T _ i hi
  rw [sequence_length_equals_bound hinv T] at hi
  have hi' : i < minimal_termination_step hinv T.stratum_inclusion T.ideal T.mult T.boundary := hi
  have hle : i ≤ minimal_termination_step hinv T.stratum_inclusion T.ideal T.mult T.boundary := le_of_lt hi'
  have hobj := canonical_extension_obj_at_n hinv T.stratum_inclusion T.ideal T.mult T.boundary i hle
  rw [resolve_structure_unfold, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_center_eq,
    deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq,
    center_eq_comap_of_lt hinv T.stratum_inclusion T.ideal T.mult T.boundary i hi',
    ideal_of_extended_chain hinv T.stratum_inclusion T.ideal T.mult T.boundary i hle,
    boundary_of_extended_chain_ideal_sheaf_smooth_resolution hinv T.stratum_inclusion T.ideal T.mult T.boundary i hle,
    center_eq_constructed_from_ideal_boundary]
  exact (center_comap_eq_comap_center hobj _ T.mult _).symm

private theorem invariant_under_comap_eq {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (m : ℕ) (E : List B.IdealSheafData) :
    minimal_cover_size (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      minimal_cover_size J m E := by
  subst h
  simp

theorem invariant_nonzero (boundary_theory_2 : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i < (resolve_structure_from_data hinv T).length,
        minimal_cover_size ((resolve_structure_from_data hinv T).ideal i) T.mult
          ((resolve_structure_from_data hinv T).boundary i) ≠ 0 := by
  intro T _ i hi
  rw [sequence_length_equals_bound] at hi
  have hlt : i < minimal_termination_step hinv T.stratum_inclusion T.ideal T.mult T.boundary := hi
  have hle : i ≤ minimal_termination_step hinv T.stratum_inclusion T.ideal T.mult T.boundary := Nat.le_of_lt hlt
  have exists_orthogonal_nilpotent_element : minimal_cover_size
      ((deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) i).ideal
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) i).length) T.mult
      ((deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) i).boundary
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) i).length) ≠ 0 :=
    step_below_bound_has_nonzero_boundary hinv T i hlt
  have q_exists := invariant_under_comap_eq
      (canonical_extension_obj_at_n hinv T.stratum_inclusion T.ideal T.mult T.boundary i hle)
      ((deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) i).ideal
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) i).length) T.mult
      ((deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) i).boundary
        (deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv
          (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) i).length)
  rw [resolve_structure_unfold, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq,
    deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq,
    ideal_of_extended_chain hinv T.stratum_inclusion T.ideal T.mult T.boundary i hle,
    boundary_of_extended_chain_ideal_sheaf_smooth_resolution hinv T.stratum_inclusion T.ideal T.mult T.boundary i hle]
  intro h0
  exact exists_orthogonal_nilpotent_element (q_exists.symm.trans h0)

private theorem membership_preserved_under_comap {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (F : List Y.IdealSheafData) (m : ℕ)
    (h_nat_degree_bound_3 : ∀ y ∈ ideal_sheaf_vanishing_set J m, ideal_sheaf_list_equivalence.boundary_condition_ideal_sheaf_list_equivalence F J y)
    (x : ↥X) (hx : x ∈ ideal_sheaf_vanishing_set (J.comap (eqToHom h)) m) :
    ideal_sheaf_list_equivalence.boundary_condition_ideal_sheaf_list_equivalence (List.map (fun D => D.comap (eqToHom h)) F)
      (J.comap (eqToHom h)) x := by
  subst h
  have hx' : x ∈ ideal_sheaf_vanishing_set J m := by simpa using hx
  simpa using h_nat_degree_bound_3 x hx'

theorem boundary_covers_ideal_locus (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i ≤ (resolve_structure_from_data hinv T).length,
        ∀ x ∈ ideal_sheaf_vanishing_set ((resolve_structure_from_data hinv T).ideal i) T.mult,
          ideal_sheaf_list_equivalence.boundary_condition_ideal_sheaf_list_equivalence ((resolve_structure_from_data hinv T).boundary i)
            ((resolve_structure_from_data hinv T).ideal i) x := by
  intro T hT i hi
  have epsilon_bound_v2 : i ≤ minimal_termination_step hinv T.stratum_inclusion T.ideal T.mult T.boundary := by
    rwa [sequence_length_equals_bound] at hi
  have fiber_product_construction := ideal_of_extended_chain hinv T.stratum_inclusion T.ideal T.mult T.boundary i epsilon_bound_v2
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := boundary_of_extended_chain_ideal_sheaf_smooth_resolution hinv T.stratum_inclusion T.ideal T.mult T.boundary i epsilon_bound_v2
  have h_nat_degree_bound_3 : ∀ y ∈ ideal_sheaf_vanishing_set ((truncation_tower hinv T i).ideal
        (truncation_tower hinv T i).length) T.mult,
      ideal_sheaf_list_equivalence.boundary_condition_ideal_sheaf_list_equivalence
        ((truncation_tower hinv T i).boundary (truncation_tower hinv T i).length)
        ((truncation_tower hinv T i).ideal (truncation_tower hinv T i).length) y :=
    (step_preserves_validity h_boundary_class hinv T hT i).boundary_condition_2
  rw [resolve_structure_unfold]
  intro x hx
  rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq, fiber_product_construction] at hx
  rw [deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq, fiber_product_construction, homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
  refine membership_preserved_under_comap _ _ _ T.mult ?_ x hx
  exact h_nat_degree_bound_3

theorem main_inductive_step_ideal_sheaf_smooth_resolution_2 (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i < (resolve_structure_from_data hinv T).length,
        ideal_sheaf_relation ((resolve_structure_from_data hinv T).blowup_sequence_term i)
          (tower_with_ideal_data.composed_projection (resolve_structure_from_data hinv T) i)
          ((resolve_structure_from_data hinv T).ideal i) T.mult
          (tower_with_ideal_data.boundary_support_union (resolve_structure_from_data hinv T) i)
          ((resolve_structure_from_data hinv T).center i) := by
  intro T hT i hi
  exact ideal_sheaf_relation.mk_3
    (center_support_subset_target h_boundary_class hinv T hT i hi)

private theorem monomial_key_strict_lt_implies_le {n n' : ℕ} {a : ideal_sheaf_list_equivalence.monomial_key n} {b : ideal_sheaf_list_equivalence.monomial_key n'}
    (h : ideal_sheaf_list_equivalence.monomial_key.finite_index_full_lattice a b) : ideal_sheaf_list_equivalence.monomial_key.Le a b := by
  unfold ideal_sheaf_list_equivalence.monomial_key.Le
  exact Or.inl h

private theorem comap_refl_id_ideal_sheaf_smooth_resolution {A : Scheme.{u}} (h : A = A)
    (D : A.IdealSheafData) : D.comap (eqToHom h) = D := by
  rw [eqToHom_refl]
  simp

private theorem map_comap_refl_id {A : Scheme.{u}} (h : A = A)
    (E : List A.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) E = E := by
  induction E with
  | nil => rfl
  | cons _ _ _ => simp

private theorem le_preserved_under_comap {A B A' B' : Scheme.{u}} (h : A = B) (h' : A' = B')
    (m : ℕ) (J : B.IdealSheafData) (E : List B.IdealSheafData)
    (J' : B'.IdealSheafData) (E' : List B'.IdealSheafData)
    (hle : ideal_sheaf_list_equivalence.monomial_key.Le (ideal_sheaf_list_equivalence.F_b_relation J m E) (ideal_sheaf_list_equivalence.F_b_relation J' m E')) :
    ideal_sheaf_list_equivalence.monomial_key.Le
      (ideal_sheaf_list_equivalence.F_b_relation (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E))
      (ideal_sheaf_list_equivalence.F_b_relation (J'.comap (eqToHom h')) m
        (List.map (fun D => D.comap (eqToHom h')) E')) := by
  subst h
  subst h'
  rw [map_comap_refl_id rfl E, map_comap_refl_id rfl E',
    comap_refl_id_ideal_sheaf_smooth_resolution rfl J, comap_refl_id_ideal_sheaf_smooth_resolution rfl J']
  exact hle

theorem boundary_ideal_measure_monotone (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ t : ℕ, t + 1 < (resolve_structure_from_data hinv T).length →
        (ideal_sheaf_list_equivalence.F_b_relation ((resolve_structure_from_data hinv T).ideal t) T.mult
            ((resolve_structure_from_data hinv T).boundary t)).Le
          (ideal_sheaf_list_equivalence.F_b_relation ((resolve_structure_from_data hinv T).ideal (t + 1)) T.mult
            ((resolve_structure_from_data hinv T).boundary (t + 1))) := by
  intro T hT t ht
  rw [sequence_length_equals_bound hinv T] at ht
  have flat_subproperty_from_valuation_separation : t + 1 < minimal_termination_step hinv T.stratum_inclusion T.ideal T.mult T.boundary := ht
  have height_of_finite_family_nonneg : t < minimal_termination_step hinv T.stratum_inclusion T.ideal T.mult T.boundary :=
    Nat.lt_of_succ_lt flat_subproperty_from_valuation_separation
  have reduce_polynomial_identity_to_S : deformation_data_ideal_sheaf_smooth_resolution.diagram_step_good_condition (truncation_tower hinv T t) :=
    below_minimal_no_termination hinv T.stratum_inclusion T.ideal T.mult T.boundary t height_of_finite_family_nonneg
  have tower_growth_result : truncation_tower hinv T (t + 1) =
      deformation_data_ideal_sheaf_smooth_resolution.diagram_step_advance hinv (truncation_tower hinv T t) :=
    deformation_data_ideal_sheaf_smooth_resolution.iterate_step_recurrence hinv
      (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary) t
  have hTop : shift_tower_structure T (truncation_tower hinv T (t + 1)) =
      admissible_chart_construction (shift_tower_structure T (truncation_tower hinv T t)) := by
    rw [tower_growth_result]
    exact inverse_of_valid_equals_next hinv T (truncation_tower hinv T t) reduce_polynomial_identity_to_S
  have hloc := step_preserves_validity h_boundary_class hinv T hT t
  have exists_orthogonal_nilpotent_element := step_below_bound_has_nonzero_boundary hinv T t height_of_finite_family_nonneg
  have base_expansion_le := step_below_bound_has_nonzero_boundary hinv T (t + 1) flat_subproperty_from_valuation_separation
  have ball_fun := boundary_length_zero_or_strictly_smaller h_boundary_class hloc exists_orthogonal_nilpotent_element
  rw [← hTop] at ball_fun
  have hlt : ideal_sheaf_list_equivalence.monomial_key.finite_index_full_lattice
      (ideal_sheaf_list_equivalence.F_b_relation (shift_tower_structure T (truncation_tower hinv T t)).ideal T.mult
        (shift_tower_structure T (truncation_tower hinv T t)).boundary)
      (ideal_sheaf_list_equivalence.F_b_relation (shift_tower_structure T (truncation_tower hinv T (t + 1))).ideal T.mult
        (shift_tower_structure T (truncation_tower hinv T (t + 1))).boundary) := by
    rcases ball_fun with h | h
    · exact absurd h base_expansion_le
    · exact h
  have hle := monomial_key_strict_lt_implies_le hlt
  rw [resolve_structure_unfold,
    deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq,
    deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_boundary_eq,
    ideal_of_extended_chain hinv T.stratum_inclusion T.ideal T.mult T.boundary t (Nat.le_of_lt height_of_finite_family_nonneg),
    ideal_of_extended_chain hinv T.stratum_inclusion T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt flat_subproperty_from_valuation_separation),
    boundary_of_extended_chain_ideal_sheaf_smooth_resolution hinv T.stratum_inclusion T.ideal T.mult T.boundary t (Nat.le_of_lt height_of_finite_family_nonneg),
    boundary_of_extended_chain_ideal_sheaf_smooth_resolution hinv T.stratum_inclusion T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt flat_subproperty_from_valuation_separation)]
  exact le_preserved_under_comap _ _ T.mult _ _ _ _ hle

structure valid_tower_structure (F : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : Prop where
  tower_data :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i < (F T).length,
        ↑((F T).center i).support ⊆ tower_with_ideal_data.boundary_support_union (F T) i
  cert :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i < (F T).length,
        ideal_sheaf_relation ((F T).blowup_sequence_term i) (tower_with_ideal_data.composed_projection (F T) i) ((F T).ideal i) T.mult
          (tower_with_ideal_data.boundary_support_union (F T) i) ((F T).center i)
  center_eq :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i < (F T).length,
        (F T).center i = refined_ideal_sheaf ((F T).ideal i) T.mult ((F T).boundary i)
  w_tower_axiom :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i < (F T).length, minimal_cover_size ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  power_bound_by_two_pow_size :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ t : ℕ, t + 1 < (F T).length →
        (ideal_sheaf_list_equivalence.F_b_relation ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (ideal_sheaf_list_equivalence.F_b_relation ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  tower_data_2 :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i ≤ (F T).length,
        ∀ x ∈ ideal_sheaf_vanishing_set ((F T).ideal i) T.mult,
          ideal_sheaf_list_equivalence.boundary_condition_ideal_sheaf_list_equivalence ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ∀ i < (F T).length, (((F T).center i).support : Set ↥((F T).blowup_sequence_term i)).Nonempty
  ideal_sheaf_construction_has_property :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      tower_with_ideal_data.terminal_ideal_is_top (F T)
  h_valid_tower :
    ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
      ideal_sheaf_vanishing_set T.ideal T.mult = ∅ → (F T).length = 0

theorem tower_construction_satisfies_validity (h_boundary_class : boundary_theory_class.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) : valid_tower_structure (resolve_structure_from_data hinv) :=
  { tower_data :=
      center_support_subset_target h_boundary_class hinv
    cert := main_inductive_step_ideal_sheaf_smooth_resolution_2 h_boundary_class hinv
    center_eq := center_eq_constructed h_boundary_class hinv
    w_tower_axiom := invariant_nonzero h_boundary_class hinv
    power_bound_by_two_pow_size := boundary_ideal_measure_monotone h_boundary_class hinv
    tower_data_2 := boundary_covers_ideal_locus h_boundary_class hinv
    center_nonempty := center_support_nonempty h_boundary_class hinv
    ideal_sheaf_construction_has_property := sequence_satisfies_property h_boundary_class hinv
    h_valid_tower := empty_ideal_gives_empty_sequence hinv }

end ideal_sheaf_smooth_resolution

end
