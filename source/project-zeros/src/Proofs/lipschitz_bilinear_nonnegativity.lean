module
public import Proofs.field_element_sum
public import Proofs.field_isometry_condition
public import Proofs.galois_ideal_height_bound
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.entropy_step_convolution
import Proofs.projection_orth_decomp

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem h_nonneg_sieve_error_offset_bounds (p : place_type_measure_minkowski_constructions L) : 0 ≤ h.normalized_log_norm_field_ext_galois_submodule p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem bilipschitz_bilinear_form (p : place_type_measure_minkowski_constructions L) (u u' : h.W.M.F) {n : (h.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : (h.pair_equiv_fin_mul p).lub_value n = 0) :
    |(h.pair_equiv_fin_mul p).b u n - (h.pair_equiv_fin_mul p).b u' n| ≤ dist u u' * dist n filtration_data_field_galois_approximation.o := by
  have key := ((h.pair_equiv_fin_mul p).g_lipschitz_and_bilinear_bound u u').2.2.2.2 n filtration_data_field_galois_approximation.o hn (h.pair_equiv_fin_mul p).rank_zero_eq_zero
  simp only [(h.pair_equiv_fin_mul p).b_at_origin_is_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist (h.pair_equiv_fin_mul p).sub_unit_trivial u u') dist_nonneg)

theorem lipschitz_bound_on_w_function (ν : h.geometric_data) (u u' : h.W.M.F) :
    |field_element_sum ν u - field_element_sum ν u'| ≤ dist u u' * h.weighted_log_distance ν := by
  unfold field_element_sum masking_structure.weighted_log_distance
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw := h_nonneg_sieve_error_offset_bounds h p
  calc |h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b u (ν.n p) - h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b u' (ν.n p)|
      = h.normalized_log_norm_field_ext_galois_submodule p * |(h.pair_equiv_fin_mul p).b u (ν.n p) - (h.pair_equiv_fin_mul p).b u' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.normalized_log_norm_field_ext_galois_submodule p * (dist u u' * dist (ν.n p) filtration_data_field_galois_approximation.o) :=
        mul_le_mul_of_nonneg_left (bilipschitz_bilinear_form h p u u' (ν.lub_value p)) hw
    _ = dist u u' * (h.normalized_log_norm_field_ext_galois_submodule p * dist (ν.n p) filtration_data_field_galois_approximation.o) := by ring

theorem lipschitz_constant_nonneg (ν : h.geometric_data) : 0 ≤ h.weighted_log_distance ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (h_nonneg_sieve_error_offset_bounds h p) dist_nonneg

theorem bilinear_form_nonnegativity {Γ Δ : Type} {W₀ : product_finite_type → Γ} {Z : product_finite_type → Δ} (hW : Loc W₀) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z)
    (sep_implies_finite : Indep W₀ Z) {S t : h.W.M.F} (hS : is_nonpositive_on_special_set S) (map_c4_c6 : stabilizer_of_coloring Z S) (ht : is_nonpositive_on_special_set t) (h_local_bound_2 : stabilizer_of_coloring W₀ t)
    (htP : field_surj_onto h t) (p : place_type_measure_minkowski_constructions L) : 0 ≤ (h.pair_equiv_fin_mul p).b S ((h.pair_equiv_fin_mul p).base_point t) := by
  haveI := h.is_dense_field_ext
  have h0 : inner_product_form t S = 0 := probabilistic_independence_bounds.inner_indep_families_zero sep_implies_finite ht h_local_bound_2 map_c4_c6
  have hc : inner_product_form S.is_rat_of t.is_rat_of = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub (h.pair_equiv_fin_mul p).sub_unit_trivial, probabilistic_independence_bounds.is_nonpositive_on_special_set.step_mean hS, inner_symm_normed_cone_structure, h0]; ring
  exact hc ▸ ((h.pair_equiv_fin_mul p).inner_product_and_distance_inequality S t).1

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
