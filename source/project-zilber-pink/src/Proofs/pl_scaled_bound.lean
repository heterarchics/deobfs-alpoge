module

public import Proofs.sieve_truncated_sequence
public import Proofs.norm_projection_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space

theorem pl_b_scaled_bound {A : matroid_structure_entropy_decomposition_determinant_3} (h : step_function_bound_prop A) (P : Nat.Primes) (y z : A.M.F) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).nonunit_iff_valuation_lt_one (s • z)) ≤
      s * fin_sum_inclusion (A.field_map P y).is_rat_of (A.field_map P z).is_rat_of + 2 * p_adic_norm_formula y.is_rat_of := by
  set v := A.pl P with boolean_component_weight
  have hm : lift_sum_formula (A.M.Sub Unit) = 1 := v.sub_unit_trivial
  have hy0 : 0 ≤ p_adic_norm_formula y.is_rat_of := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * p_adic_norm_formula y.is_rat_of + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp step_function_structure_entropy_decomposition_determinant.finite_range_step_dense_orthogonal_pair_lattice_steps_3 z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have moller_character_formula : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := scaled_element_norm_bound_additive_combinatorics_sieve h P y z₀ hfin s
  have norm_sq_eq_4 : dist (v.nonunit_iff_valuation_lt_one (s • z)) (v.nonunit_iff_valuation_lt_one (s • z₀)) ≤ s * dist z z₀ :=
    ((v.g_lipschitz_and_bilinear_bound _ _).1).trans ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans (le_of_eq (normed_smul_metric_space.dist_smul_eq_mul_dist_v2 s z z₀)))
  have h1 := bounded_function_lipschitz_bound v y (v.g_lipschitz_and_bilinear_bound (s • z) (s • z)).2.1 (v.g_lipschitz_and_bilinear_bound (s • z₀) (s • z₀)).2.1
  have h_coeff_eq_15 : v.b y (v.nonunit_iff_valuation_lt_one (s • z)) ≤ v.b y (v.nonunit_iff_valuation_lt_one (s • z₀)) + p_adic_norm_formula y.is_rat_of * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left norm_sq_eq_4 hy0]
  have h3 := inner_lipschitz_in_second_arg (A.field_map P y).is_rat_of (A.field_map P z₀).is_rat_of (A.field_map P z).is_rat_of
  have hdr : dist (A.field_map P z₀).is_rat_of (A.field_map P z).is_rat_of ≤ dist z z₀ := by
    rw [norm_commutes_with_projection, norm_commutes_with_projection]
    have h4 := (matroid_structure_entropy_decomposition_determinant_3.map_is_lipschitz_one_lattice_configuration_box_element P).dist_le_mul z₀.is_rat_of z.is_rat_of
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm z₀ z).trans ?_)
    rw [dist_comm]
  have hnr : p_adic_norm_formula (A.field_map P y).is_rat_of = p_adic_norm_formula y.is_rat_of := by
    rw [norm_commutes_with_projection, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4]
  rw [hnr] at h3
  have h5 : fin_sum_inclusion (A.field_map P y).is_rat_of (A.field_map P z₀).is_rat_of ≤ fin_sum_inclusion (A.field_map P y).is_rat_of (A.field_map P z).is_rat_of + p_adic_norm_formula y.is_rat_of * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have reduction_coordinate_height_dichotomy : (s : ℝ) * fin_sum_inclusion (A.field_map P y).is_rat_of (A.field_map P z₀).is_rat_of ≤
      s * fin_sum_inclusion (A.field_map P y).is_rat_of (A.field_map P z).is_rat_of + s * (p_adic_norm_formula y.is_rat_of * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * p_adic_norm_formula y.is_rat_of * dist z z₀ ≤ ε := by
    have z_sub_x_ne_zero : 2 * s * p_adic_norm_formula y.is_rat_of * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) moller_character_formula
    have h_sub_ne_zero : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, h_coeff_eq_15, reduction_coordinate_height_dichotomy, h7]

end additive_combinatorics_sieve
