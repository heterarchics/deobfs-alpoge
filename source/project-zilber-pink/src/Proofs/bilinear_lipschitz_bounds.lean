module

public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space

variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

def codimension_irreducible_component_dimension_3 (u x : step_function_structure_entropy_decomposition_determinant 𝔏) : ℝ := v.b u (v.nonunit_iff_valuation_lt_one x) - fin_sum_inclusion u x

theorem zero_component_implies_identity_additive_combinatorics_sieve {x : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) : x.is_rat_of = x := by
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [hx, neg_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]

theorem difference_nonneg {u x : step_function_structure_entropy_decomposition_determinant 𝔏} (hu : u.step_mean = 0) (hx : x.step_mean = 0) : 0 ≤ codimension_irreducible_component_dimension_3 v u x := by
  have h := (v.inner_product_and_distance_inequality u x).1
  rw [zero_component_implies_identity_additive_combinatorics_sieve hu, zero_component_implies_identity_additive_combinatorics_sieve hx] at h
  unfold codimension_irreducible_component_dimension_3
  linarith

theorem b_lipschitz_in_y_additive_combinatorics_sieve {y y' : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hy' : y'.step_mean = 0) {n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X}
    (hn : v.atom_2 n = 0) : |v.b y n - v.b y' n| ≤ dist y y' * dist n chain_of_boxes.o := by
  have h := (v.g_lipschitz_and_bilinear_bound y y').2.2.2.2 n chain_of_boxes.o hn v.rank_zero_eq_zero
  rw [v.b_at_origin_is_zero, v.b_at_origin_is_zero, sub_zero, sub_zero, zero_component_implies_identity_additive_combinatorics_sieve hy, zero_component_implies_identity_additive_combinatorics_sieve hy'] at h
  exact h

theorem b_lipschitz_in_n_additive_combinatorics_sieve {y : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) {n n' : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : v.atom_2 n = 0)
    (hn' : v.atom_2 n' = 0) : |v.b y n - v.b y n'| ≤ p_adic_norm_formula y * dist n n' := by
  have h0 : ∀ m, v.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have := v.b_scales_linearly (0 : ℝ≥0) 0 y m
    rw [step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at this
    rw [this, NNReal.coe_zero, zero_mul]
  have hz : ((0 : ℝ≥0) • y).step_mean = 0 := by rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero]
  have h := (v.g_lipschitz_and_bilinear_bound y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  rw [h0, h0, sub_zero, sub_zero, zero_component_implies_identity_additive_combinatorics_sieve hy, zero_component_implies_identity_additive_combinatorics_sieve hz, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3] at h
  simpa [normed_smul_metric_space.p_adic_norm_formula] using h

theorem b_joint_lipschitz {y y' x x' : step_function_structure_entropy_decomposition_determinant 𝔏} (hy : y.step_mean = 0) (hy' : y'.step_mean = 0) (hx : x.step_mean = 0)
    (hx' : x'.step_mean = 0) :
    |v.b y (v.nonunit_iff_valuation_lt_one x) - v.b y' (v.nonunit_iff_valuation_lt_one x')| ≤ p_adic_norm_formula y * dist x x' + dist y y' * p_adic_norm_formula x' := by
  have hl := v.g_lipschitz_and_bilinear_bound x x'
  have h1 := b_lipschitz_in_n_additive_combinatorics_sieve v hy (hl.2.1) ((v.g_lipschitz_and_bilinear_bound x' x).2.1) (n := v.nonunit_iff_valuation_lt_one x) (n' := v.nonunit_iff_valuation_lt_one x')
  have h2 := b_lipschitz_in_y_additive_combinatorics_sieve v hy hy' ((v.g_lipschitz_and_bilinear_bound x' x).2.1) (n := v.nonunit_iff_valuation_lt_one x')
  rw [v.dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve hx'] at h2
  have hd : dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') ≤ dist x x' := by
    have := hl.1
    rwa [zero_component_implies_identity_additive_combinatorics_sieve hx, zero_component_implies_identity_additive_combinatorics_sieve hx'] at this
  have hy0 := normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 y
  calc |v.b y (v.nonunit_iff_valuation_lt_one x) - v.b y' (v.nonunit_iff_valuation_lt_one x')|
      ≤ |v.b y (v.nonunit_iff_valuation_lt_one x) - v.b y (v.nonunit_iff_valuation_lt_one x')| + |v.b y (v.nonunit_iff_valuation_lt_one x') - v.b y' (v.nonunit_iff_valuation_lt_one x')| := abs_sub_le _ _ _
    _ ≤ p_adic_norm_formula y * dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') + dist y y' * p_adic_norm_formula x' := add_le_add h1 h2
    _ ≤ p_adic_norm_formula y * dist x x' + dist y y' * p_adic_norm_formula x' := by gcongr

theorem b_diag_equals_norm_sq {x : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) : v.b x (v.nonunit_iff_valuation_lt_one x) = p_adic_norm_formula x ^ 2 := by
  have h1 := (v.inner_product_and_distance_inequality x x).1
  have h2 := v.bilinear_form_bounded_by_norm_times_distance x (v.nonunit_iff_valuation_lt_one x)
  rw [v.dist_projection_to_origin_eq_norm, zero_component_implies_identity_additive_combinatorics_sieve hx] at h2
  rw [zero_component_implies_identity_additive_combinatorics_sieve hx, normed_smul_metric_space.norm_sq_eq_sq_norm] at h1
  have h3 := (abs_le.mp h2).2
  nlinarith

theorem valuation_comap_le {x x' : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : x.step_mean = 0) (hx' : x'.step_mean = 0) :
    dist x x' ^ 2 - 2 * (codimension_irreducible_component_dimension_3 v x' x + codimension_irreducible_component_dimension_3 v x x') ≤ dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') ^ 2 := by
  have hl := (v.g_lipschitz_and_bilinear_bound x x').2.2.2.2 (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x') (v.g_lipschitz_and_bilinear_bound x x).2.1
    (v.g_lipschitz_and_bilinear_bound x' x').2.1
  rw [zero_component_implies_identity_additive_combinatorics_sieve hx, zero_component_implies_identity_additive_combinatorics_sieve hx', b_diag_equals_norm_sq v hx, b_diag_equals_norm_sq v hx'] at hl
  have hD := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure x x'
  have hc := normed_smul_metric_space.hermitian_trace_form_symmetric x x'
  have e1 := difference_nonneg v hx' hx
  have e2 := difference_nonneg v hx hx'
  unfold codimension_irreducible_component_dimension_3 at e1 e2 ⊢
  have h := (abs_le.mp hl).2
  have quadratic_form_real_part_nonnegativity := dist_nonneg (x := v.nonunit_iff_valuation_lt_one x) (y := v.nonunit_iff_valuation_lt_one x')
  have moller_character_formula := dist_nonneg (x := x) (y := x')
  nlinarith [sq_nonneg (dist x x' - dist (v.nonunit_iff_valuation_lt_one x) (v.nonunit_iff_valuation_lt_one x'))]

end additive_combinatorics_sieve
