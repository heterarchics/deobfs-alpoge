module
public import Proofs.field_isometry_surjection
public import Proofs.continuous_lub_selection
public import Proofs.height_limit_bound
public import Proofs.dense_module_construction
public import Proofs.step_function_energy
public import Proofs.angle_step_function_bounds
import Proofs.ball_truncation_lattice
import Proofs.step_function_integral_3
import Proofs.joint_measure_shifts
import Proofs.projection_orth_decomp
import Proofs.step_function_operations

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

section theory_with_continuous_lub
variable {𝔏 : Type} [valued_complete_lattice 𝔏] (v : theory_with_continuous_lub 𝔏)

theorem projection_kills_element (y : step_function_structure_entropy_decomposition_determinant 𝔏) : v.atom_2 (v.nonunit_iff_valuation_lt_one y) = 0 :=
  (v.g_lipschitz_and_bilinear_bound y y).2.1

theorem is_lipschitz_continuous_lub_embedding (y y' : step_function_structure_entropy_decomposition_determinant 𝔏) : dist (v.nonunit_iff_valuation_lt_one y) (v.nonunit_iff_valuation_lt_one y') ≤ dist y y' :=
  (v.g_lipschitz_and_bilinear_bound y y').1.trans (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist v.sub_unit_trivial y y')

theorem tangent_cone_nonneg {y : step_function_structure_entropy_decomposition_determinant 𝔏} {φ : ℝ} (hφ : 0 ≤ φ) (hy : step_function_threshold_probabilistic_independence_bounds y.is_rat_of φ) :
    v.T.main_estimates_and_descent (v.nonunit_iff_valuation_lt_one y).pt.1 φ :=
  angle_step_function_bounds.dual_angle_bound_via_base_point v hφ hy

theorem scaling_preserves_positivity (hm : lift_sum_formula 𝔏 = 1) (y : step_function_structure_entropy_decomposition_determinant 𝔏) (a : ℝ≥0) : step_function_threshold_probabilistic_independence_bounds (y.is_rat_trunc a).is_rat_of (2 * (a : ℝ)) := by
  have ha0 : (0 : ℝ) ≤ a := a.2
  have bound_monotone_exponent : (y.is_rat_trunc a).step_mean ≤ a := by
    have hs : ∀ β, (y.is_rat_trunc a).step β ≤ (step_function_structure_entropy_decomposition_determinant.const (a : ℝ) : step_function_structure_entropy_decomposition_determinant 𝔏).step β := by
      intro β
      rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := step_function_structure_entropy_decomposition_determinant.monotone_in_step_orthogonal_pair_lattice_steps hs
    rwa [step_function_structure_entropy_decomposition_determinant.mass_const, hm, mul_one] at h
  have hlo : -(a : ℝ) ≤ (y.is_rat_trunc a).step_mean := by
    have hs : ∀ β, (step_function_structure_entropy_decomposition_determinant.const (-(a : ℝ)) : step_function_structure_entropy_decomposition_determinant 𝔏).step β ≤ (y.is_rat_trunc a).step β := by
      intro β
      rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
      split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | (exfalso; linarith)
    have h := step_function_structure_entropy_decomposition_determinant.monotone_in_step_orthogonal_pair_lattice_steps hs
    rwa [step_function_structure_entropy_decomposition_determinant.mass_const, hm, mul_one] at h
  refine ⟨?_, fun β hβ => ?_⟩
  · have h1 : -(2 * (a : ℝ)) - -(y.is_rat_trunc a).step_mean ≤ -(a : ℝ) := by linarith
    rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, if_pos h1]
  · have h1 : ¬ β - -(y.is_rat_trunc a).step_mean ≤ -(a : ℝ) := by push_neg; linarith
    have h2 : ¬ β - -(y.is_rat_trunc a).step_mean ≤ (a : ℝ) := by push_neg; linarith
    rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, if_neg h1, if_neg h2]

theorem dist_to_scaled_approximation {x : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : subgaussian_moment_bound x) {a : ℝ≥0} (ha : 0 < a) :
    dist x (x.is_rat_trunc a) ≤ 4 * p_adic_norm_formula x ^ 2 / a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h := hx.trunc_dist_sq_bound (σ := p_adic_norm_formula x) le_rfl ha (k := 2) (by norm_num)
  have key : dist x (x.is_rat_trunc a) ^ 2 ≤ (4 * p_adic_norm_formula x ^ 2 / a) ^ 2 :=
    h.trans_eq (by push_cast; field_simp; ring)
  have hc : 0 ≤ 4 * p_adic_norm_formula x ^ 2 / a := by positivity
  nlinarith [key, hc, dist_nonneg (x := x) (y := x.is_rat_trunc a)]

theorem exists_lattice_point_near_projection {x : step_function_structure_entropy_decomposition_determinant 𝔏} (hx : subgaussian_moment_bound x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : v.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, v.atom_2 n = 0 ∧ v.T.main_estimates_and_descent n.pt.1 (2 * (a : ℝ)) ∧
      dist n (v.nonunit_iff_valuation_lt_one x) ≤ 4 * p_adic_norm_formula x ^ 2 / a := by
  refine ⟨v.nonunit_iff_valuation_lt_one (x.is_rat_trunc a), projection_kills_element v _, tangent_cone_nonneg v (by positivity) (scaling_preserves_positivity v.sub_unit_trivial x a), ?_⟩
  calc dist (v.nonunit_iff_valuation_lt_one (x.is_rat_trunc a)) (v.nonunit_iff_valuation_lt_one x) ≤ dist (x.is_rat_trunc a) x := is_lipschitz_continuous_lub_embedding v _ _
    _ = dist x (x.is_rat_trunc a) := dist_comm _ _
    _ ≤ 4 * p_adic_norm_formula x ^ 2 / a := dist_to_scaled_approximation hx ha

end theory_with_continuous_lub

section Host
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem condition_implies_lattice_point_approximation {x : h.W.M.F} (hx : field_surj_onto h x) : subgaussian_moment_bound x := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact W_F_satisfies (W := h.W) hy

theorem exists_lattice_point_near_projection_relative (p : transcendental_witness L) {x : h.W.M.F} (hx : field_surj_onto h x) {a : ℝ≥0} (ha : 0 < a) :
    ∃ n : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X, (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).atom_2 n = 0 ∧ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.main_estimates_and_descent n.pt.1 (2 * (a : ℝ)) ∧
      dist n ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one x) ≤ 4 * p_adic_norm_formula x ^ 2 / a :=
  exists_lattice_point_near_projection (h.valuation_subring_from_prime_ideal_valuation_galois_descent p) (condition_implies_lattice_point_approximation h hx) ha

end Host

end additive_combinatorics_sieve.Field.field_galois_approximation.lattice_point_approximation
