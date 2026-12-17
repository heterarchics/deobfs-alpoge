import Proofs.sieve_bilinear_axioms
import Proofs.indicator_weight_bounds
import Proofs.evaluation_lipschitz_scaling
import Proofs.shear_matrix_discriminant

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.lattice_weighted_bounds NumberField height_bound_monomial_system

namespace shift_by_integer_preserves_lift
section Pair
variable {A : masking_structure} {P : A.pair_type_of_A_F} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : witt_vector_over_Zp P.1} {u y z : Fin (K + 2) → (A.residue_map_abbrev P).M.F}
  {x z' : (A.residue_map_abbrev P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (weight_nnratio v • y v) ≤ 2)
  (hx : dist x (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t)) ≤ 1)
include hd hu hx

theorem dist_bound_via_approximation_diophantine_approximation_parameters {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => weight_nnratio v • z v) (constant_term_to_one_point t))
      ((∑ v : Fin (K + 2), weight_nnratio v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), weight_nnratio v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have realized_L_lipschitz := (dist_and_weight_bound (A.residue_map_abbrev P).mass P.1 (N := fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (shear_update_and_product_bounds.zmod_to_algebraic_closure_injective.comp inj) u
    (fun v => weight_nnratio v • z v) (constant_term_to_one_point t)).1
  have sum : ∑ v, dist (u v) (weight_nnratio v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (weight_nnratio v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have triangular_map := dist_triangle (u v) (weight_nnratio v • y v) (weight_nnratio v • z v)
      rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure] at triangular_map
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (weight_nnratio v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, weight_nnratio_sum]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (realized_L_lipschitz.trans sum)) exact).trans_eq (by ring))

theorem norm_inequality_with_mean_zero (pair_to_index : midpoint_distance_bound_sieve_bilinear_intersection_axioms) {r ρ μ : ℝ} (poly_f : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, norm_from_origin (y v) = ρ)
    (hz : ∀ v, norm_from_origin (z v) = r) (hr : norm_from_origin z' = r) (mean : z'.step_mean = 0)
    (def_X : ∑ v, r * (r - dist (u v) (z v)) - μ ≤ inner_product_form (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ norm_from_origin x.shift_by_neg_mean * r := by
  have hm : entropy_decomposition_determinant.top_val ((A.residue_map_abbrev P).M.Sub Unit) = 1 := (A.residue_map_abbrev P).mass
  have pair_from_finset := metric_sum_lower_bound_lattice_weighted_bounds_2 pair_to_index poly_f he hz hy hd hu
  have of_target := bregman_one_sided_lipschitz z' (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t)) x
  have cs := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_2 x.shift_by_neg_mean z'.shift_by_neg_mean)).2
  have c₂ := mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.projective_height_bound hm _).trans_eq hr) (norm_nonneg_normed_cone_structure_2 x.shift_by_neg_mean)
  rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm, mean, mul_zero, sub_zero, dist_symm_normed_cone_structure] at cs
  rw [hr, dist_comm, dist_symm_normed_cone_structure] at of_target
  linarith [mul_le_mul_of_nonneg_left hx poly_f.le]
end Pair

variable {A : masking_structure}
theorem commutes_with_map_lift_construction_approximation_2 (P : A.pair_type_of_A_F) (y : A.M.F) : A.fiber_map_x P y.shift_by_neg_mean = (A.fiber_map_x P y).shift_by_neg_mean := by
  rw [step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, step_function_structure_entropy_decomposition_determinant.shift_by_neg_mean, masking_structure.map_preserves_lattice_configuration_box_element_3, masking_structure.proj_translation]

theorem inner_product_distance_bound (P : A.pair_type_of_A_F) {y y' : A.M.F} {z z' : (A.residue_map_abbrev P).M.F} {e : ℝ} (h : dist (A.fiber_map_x P y) z ≤ e)
    (h' : dist (A.fiber_map_x P y') z' ≤ e) (mean : z.step_mean = 0) : inner_product_form y.shift_by_neg_mean y'.shift_by_neg_mean ≤ inner_product_form z' z + (norm_from_origin y.shift_by_neg_mean + norm_from_origin z') * e := by
  have hm : entropy_decomposition_determinant.top_val ((A.residue_map_abbrev P).M.Sub Unit) = 1 := (A.residue_map_abbrev P).mass
  have red := masking_structure.distance_increases_under_map_lattice_configuration_box_element P y.shift_by_neg_mean y'.shift_by_neg_mean
  have a := bregman_one_sided_lipschitz (A.fiber_map_x P y.shift_by_neg_mean) (A.fiber_map_x P y'.shift_by_neg_mean) z'.shift_by_neg_mean
  have b := bregman_one_sided_lipschitz z'.shift_by_neg_mean (A.fiber_map_x P y.shift_by_neg_mean) z.shift_by_neg_mean
  rw [masking_structure.map_preserves_lattice_configuration_box_element_4, dist_symm_normed_cone_structure _ z'.shift_by_neg_mean] at a
  rw [step_function_structure_entropy_decomposition_determinant.proj_bilinear_subtraction hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm _ _).trans h') (norm_nonneg_normed_cone_structure_2 y.shift_by_neg_mean)
  have b' := mul_le_mul (step_function_structure_entropy_decomposition_determinant.projective_height_bound hm z') ((step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm _ _).trans h) dist_nonneg (norm_nonneg_normed_cone_structure_2 z')
  rw [← commutes_with_map_lift_construction_approximation_2] at a' b'
  linarith

theorem exists_scaled_approximation {y : A.M.F} {ρ : ℕ} (fin : A.finite_step_range_condition y) (approximation_step_frobenius_approximation_convergence : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (hρ : 4 ≤ ρ) {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.equivariant_module ρ (weight_nnratio v * A.D y) y' ∧ dist y' (weight_nnratio v • y) ≤ 2 := by
  unfold weight_nnratio
  split_ifs
  · exact ⟨y, ⟨fin, approximation_step_frobenius_approximation_convergence, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, of_target⟩ := A.approximate_scalar_multiple_existence fin approximation_step_frobenius_approximation_convergence.exists_bounded 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, of_target⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem exists_power_in_interval {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem neg_indices_injective_mod_p {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k => ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem not_integer_multiple {s : A.computable_with_exp_bound} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) : s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.computable_with_exp_bound) * (Q : A.computable_with_exp_bound) : A.computable_with_exp_bound) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end shift_by_integer_preserves_lift

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
