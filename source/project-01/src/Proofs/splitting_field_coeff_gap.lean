module

public import Proofs.entropy_reduction_bounds
import Proofs.matrix_det_submodule_weight
import Proofs.submodule_relation_properties_2

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_submodule_construction
open normed_smul_metric_space adelic_structure matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub
variable {A : adelic_structure} {k : ℕ} (E : bounded_matrix_family A k) {P : Nat.Primes} {E' E'' : matrix_step_function_data_structure (A.res P).M k}

theorem splitting_field_uniqueness (h : E.ring_hom_on_valuation_subring P E') (h' : E.ring_hom_on_valuation_subring P E'') : E' = E'' := by
  obtain ⟨g, _, _, z, R, _⟩ := E'
  obtain ⟨g', _, _, z', R', _⟩ := E''
  obtain rfl : g = g' := funext fun v => (h.1 v).trans (h'.1 v).symm
  obtain rfl : z = z' := funext fun v => (h.2.1 v).trans (h'.2.1 v).symm
  obtain rfl : R = R' := h.2.2.trans h'.2.2.symm
  rfl

theorem splitting_field_degree_preserved (h : E.ring_hom_on_valuation_subring P E') : E'.is_real_vector = E.is_real_vector := by rw [matrix_step_function_data_structure.is_real_vector, h.2.2, matrix_step_function_data_structure.is_real_vector]

theorem splitting_field_root_transfer (h : E.ring_hom_on_valuation_subring P E') {p : ℤ × ℤ} (hp : E'.exists_nonvanishing_homogeneous (p.1, p.2)) : E.exists_nonvanishing_homogeneous (int_pair_to_rat_pair p) := by
  refine ⟨fun h₀ => hp.1 ?_, fun v h₀ => hp.2 v ?_⟩
  · obtain ⟨h₁, h₂⟩ : p.1 = 0 ∧ p.2 = 0 := by simpa [int_pair_to_rat_pair, Prod.ext_iff] using h₀
    simp [h₁, h₂]
  · have int : E.degree_shifted_map v 0 0 * p.1 + E.degree_shifted_map v 0 1 * p.2 = 0 := by
      simp only [matrix_step_function_data_structure.linear_map_preserves_reduction, E.cast, int_pair_to_rat_pair, Matrix.map_apply] at h₀
      exact_mod_cast h₀
    simpa [matrix_step_function_data_structure.linear_map_preserves_reduction, h.1] using congrArg (Int.cast : ℤ → algebraic_closure_zmod P) int

def codimension_irreducible_component_dimension_3 (E' : matrix_step_function_data_structure (A.res P).M k) (e : ℕ) : ℝ := finite_strict_complete_distance.r_log_bound (E'.atom_collection e) - finite_strict_complete_distance.r_log_bound (E.atom_collection e)

theorem coefficient_difference_nonneg (h : E.ring_hom_on_valuation_subring P E') (e : ℕ) : 0 ≤ codimension_irreducible_component_dimension_3 E E' e :=
  sub_nonneg.2 (A.preserves_lattice_configuration_box_element P (E.atom_collection e) ▸ finite_strict_complete_distance.rank_mono_2 (reduction_mass_monotone E h e))

open Classical in
def precompose_injective (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.ring_hom_on_valuation_subring P E' then ∑ j ∈ Finset.range (2 * E.is_real_vector), codimension_irreducible_component_dimension_3 E h.choose (j + 1) else 0

theorem total_coefficient_gap_explicit (h : E.ring_hom_on_valuation_subring P E') : precompose_injective E P = ∑ j ∈ Finset.range (2 * E.is_real_vector), codimension_irreducible_component_dimension_3 E E' (j + 1) := by
  have ex : ∃ E', E.ring_hom_on_valuation_subring P E' := ⟨E', h⟩
  rw [precompose_injective, dite_eq_left ex, splitting_field_uniqueness E ex.choose_spec h]

theorem total_coefficient_gap_nonneg (P : Nat.Primes) : 0 ≤ precompose_injective E P := by
  rw [precompose_injective]
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => coefficient_difference_nonneg E h.choose_spec _, le_rfl]

theorem tail_distance_upper_bound (d : entropy_structure A) (P : Nat.Primes) :
    precompose_injective E P ≤ ∑ j ∈ Finset.range (2 * E.is_real_vector), A.local_relative_measure P (gt_from_derivations E (j + 1)) (conditional_mid E (j + 1)) := by
  rw [precompose_injective]
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => reduction_degree_difference_bound E d h.choose_spec _,
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem squared_norm_bound_under_isomorphism (h : E.ring_hom_on_valuation_subring P E') {p : ℚ × ℚ} {p' : algebraic_closure_zmod P × algebraic_closure_zmod P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    hermitian_norm (E'.horner_eval.ef p') ^ 2 = hermitian_norm (E.horner_eval.ef p) ^ 2 + 2 * precompose_injective E P := by
  have below := E.quadratic_sum_formula hp
  have above := E'.quadratic_sum_formula hp'
  simp only [splitting_field_degree_preserved E h, h.2.1, map_preserves_lattice_configuration_box_element_3, (A.res P).mass] at above
  rw [A.mass] at below
  simp only [total_coefficient_gap_explicit E h, codimension_irreducible_component_dimension_3, Finset.sum_sub_distrib]
  linarith

theorem rank_drop_bound (h : E.ring_hom_on_valuation_subring P E') (p : ℤ × ℤ) (e : ℕ) :
    valued_lattice.rel ((E'.atom_collection e).map (pair_to_monomial_matrix ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.atom_collection e).map (pair_to_monomial_matrix (int_pair_to_rat_pair p) e))) ≤ codimension_irreducible_component_dimension_3 E E' e := by
  have low := (A.transfer_map_matrix_compatibility P (pair_to_monomial_matrix p e) (E.atom_collection e)).1
  rw [show matrix_map_int_to_ring ℚ (pair_to_monomial_matrix p e) = pair_to_monomial_matrix (int_pair_to_rat_pair p) e from pair_fn_commutes_with_map (Int.castRingHom ℚ) p e,
    show matrix_map_int_to_ring (algebraic_closure_zmod P) (pair_to_monomial_matrix p e) = pair_to_monomial_matrix ((p.1 : algebraic_closure_zmod P), (p.2 : algebraic_closure_zmod P)) e from
      pair_fn_commutes_with_map (Int.castRingHom (algebraic_closure_zmod P)) p e] at low
  refine (valued_lattice.rel_antimono_right _ low).trans ?_
  rw [← finite_strict_complete_distance.rel_toReal, codimension_irreducible_component_dimension_3, ← A.preserves_lattice_configuration_box_element P (E.atom_collection e), ← finite_strict_complete_distance.rel_toReal_eq_rank_sub (reduction_mass_monotone E h e)]
  exact ENNReal.toReal_mono (finite_strict_complete_distance.rank_relation_finite _ _) (distance_structure_entropy_decomposition_determinant.rel_le_of_monotone_val_preserving _ _ _ _)

theorem derivation_step_map_identity {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} (D : matrix_step_function_data_structure M k) {p : K × K} (hp : D.exists_nonvanishing_homogeneous p) (j : ℕ) :
    (D.ef p).step (D.is_real_vector - j) = (D.atom_collection (j + 1)).map (pair_to_monomial_matrix p (j + 1)) := by
  have idx : D.top_index (D.is_real_vector - j) = j + 1 := by
    rw [matrix_step_function_data_structure.top_index, show (D.is_real_vector - j : ℝ) = ((D.is_real_vector - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.step_map_divisor_eval hp]
  exact congrArg (fun e => (D.atom_collection e).map (pair_to_monomial_matrix p e)) idx

theorem distance_squared_bound_isomorphic_curves (h : E.ring_hom_on_valuation_subring P E') {p : ℤ × ℤ} (hp' : E'.exists_nonvanishing_homogeneous (p.1, p.2)) :
    dist (A.fiber_map_x P (E.ef (int_pair_to_rat_pair p))) (E'.ef (p.1, p.2)) ^ 2 ≤ 4 * E.is_real_vector * precompose_injective E P := by
  have hp := splitting_field_root_transfer E h hp'
  have hx : step_function_is_staircase (E'.ef (p.1, p.2)) 1 E.is_real_vector :=
    bounded_iff.2 (splitting_field_degree_preserved E h ▸ E'.step_identity_on_valid_points hp' ▸ E'.ratio_bound_at_origin hp'.1)
  have hy : step_function_is_staircase (A.fiber_map_x P (E.ef (int_pair_to_rat_pair p))) 1 E.is_real_vector :=
    preservation_of_height_condition P (bounded_iff.2 (E.step_identity_on_valid_points hp ▸ E.ratio_bound_at_origin hp.1))
  have mean : (E'.ef (p.1, p.2)).step_mean = (A.fiber_map_x P (E.ef (int_pair_to_rat_pair p))).step_mean := by
    rw [map_preserves_lattice_configuration_box_element_3, ← E.step_identity_on_valid_points hp, ← E'.step_identity_on_valid_points hp', E.euclidean_sequence_length_sum hp.1, E'.euclidean_sequence_length_sum hp'.1]
    simp only [h.2.1, map_preserves_lattice_configuration_box_element_3]
  have l1 : ∫ a, valued_lattice.rel ((E'.ef (p.1, p.2)).step a) ((A.fiber_map_x P (E.ef (int_pair_to_rat_pair p))).step a) ≤ precompose_injective E P := by
    rw [integral_step_function_as_sum_entropy_decomposition_determinant one_pos (r := E.is_real_vector) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hy.exists_bounded.low a (mul_one (E.is_real_vector : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => valued_lattice.rel_eq_zero_of_le_modular_lattice_metric (by rw [hx.2.2 a (mul_one (E.is_real_vector : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [sum_Ioc_eq_sum_fin _ fun a => valued_lattice.rel ((E'.ef (p.1, p.2)).step a) ((A.fiber_map_x P (E.ef (int_pair_to_rat_pair p))).step a), total_coefficient_gap_explicit E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [proj_step_commutes, derivation_step_map_identity E.tomatrix_step_function_data_structure hp, ← splitting_field_degree_preserved E h, derivation_step_map_identity E' hp']
    exact rank_drop_bound E h p _
  have law := (step_function_structure_entropy_decomposition_determinant.dist_squared_bound_by_copair_integral hx.exists_bounded hy.exists_bounded).1
  rw [step_function_structure_entropy_decomposition_determinant.integral_abs_diff_copair mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.is_real_vector.cast_nonneg (α := ℝ))]

end matrix_submodule_construction
end entropy_decomposition_determinant
