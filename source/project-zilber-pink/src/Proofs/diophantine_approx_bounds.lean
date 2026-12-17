import Proofs.sieve_bilinear_implication_chain
import Proofs.indicator_weight_bounds
import Proofs.step_function_lipschitz_2
import Proofs.vandermonde_determinant_bound

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space
open bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.lattice_weighted_bounds NumberField height_bound_monomial_system

namespace shift_by_integer_preserves_lift
section Pair
variable {A : masking_structure} {P : A.e7_structure} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : witt_vector_over_Zp P.1} {u y z : Fin (K + 2) → (A.lift_zmod_equidistribution_approximation P).M.F}
  {x z' : (A.lift_zmod_equidistribution_approximation P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (weight_nnratio v • y v) ≤ 2)
  (hx : dist x (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t)) ≤ 1)
include hd hu hx

theorem dist_bound_via_approximation_diophantine_approximation_parameters {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (fun v => weight_nnratio v • z v) (constant_term_to_one_point t))
      ((∑ v : Fin (K + 2), weight_nnratio v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), weight_nnratio v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have minimizer_stability := (lipschitz_and_norm_bound_measure_minkowski_constructions_3 (A.lift_zmod_equidistribution_approximation P).mass P.1 (N := fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) (shear_update_and_product_bounds.zmod_unit_injective.comp inj) u
    (fun v => weight_nnratio v • z v) (constant_term_to_one_point t)).1
  have sum : ∑ v, dist (u v) (weight_nnratio v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (weight_nnratio v : ℝ) * e + 2) fun v _ => ?_).trans_eq ?_
    · have three_way_shifted_sum := dist_triangle (u v) (weight_nnratio v • y v) (weight_nnratio v • z v)
      rw [normed_smul_metric_space.dist_smul_nnreal] at three_way_shifted_sum
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (weight_nnratio v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, weight_nnratio_sum]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (minimizer_stability.trans sum)) exact).trans_eq (by ring))

theorem norm_inequality_with_mean_zero (unit_factor_two : midpoint_distance_bound_sieve_bilinear_intersection_axioms) {r ρ μ : ℝ} (height_zero_real : 0 < r) (he : 2 * e ≤ r) (hy : ∀ v, p_adic_norm_formula (y v) = ρ)
    (hz : ∀ v, p_adic_norm_formula (z v) = r) (hr : p_adic_norm_formula z' = r) (mean : z'.step_mean = 0)
    (base_structure_exists : ∑ v, r * (r - dist (u v) (z v)) - μ ≤ fin_sum_inclusion (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ p_adic_norm_formula x.is_rat_of * r := by
  have hm : entropy_decomposition_determinant.lift_sum_formula ((A.lift_zmod_equidistribution_approximation P).M.Sub Unit) = 1 := (A.lift_zmod_equidistribution_approximation P).mass
  have select_by_onepoint := metric_sum_lower_bound_lattice_weighted_bounds_2 unit_factor_two height_zero_real he hz hy hd hu
  have Z_satisfies_relation := inner_lipschitz_in_second_arg z' (mackey_prime_characteristic P.1 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod P.1)) u (constant_term_to_one_point t)) x
  have cs := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 x.is_rat_of z'.is_rat_of)).2
  have c₂ := mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.le_R hm _).trans_eq hr) (norm_nonneg_normed_cone_structure_3 x.is_rat_of)
  rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm, mean, mul_zero, sub_zero, hermitian_trace_form_symmetric] at cs
  rw [hr, dist_comm, hermitian_trace_form_symmetric] at Z_satisfies_relation
  linarith [mul_le_mul_of_nonneg_left hx height_zero_real.le]
end Pair

variable {A : masking_structure}
theorem lift_proj_commutes (P : A.e7_structure) (y : A.M.F) : A.field_map P y.is_rat_of = (A.field_map P y).is_rat_of := by
  rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.is_rat_of, masking_structure.map_preserves_lattice_configuration_box_element_3, masking_structure.proj_translation]

theorem inner_product_distance_bound (P : A.e7_structure) {y y' : A.M.F} {z z' : (A.lift_zmod_equidistribution_approximation P).M.F} {e : ℝ} (h : dist (A.field_map P y) z ≤ e)
    (h' : dist (A.field_map P y') z' ≤ e) (mean : z.step_mean = 0) : fin_sum_inclusion y.is_rat_of y'.is_rat_of ≤ fin_sum_inclusion z' z + (p_adic_norm_formula y.is_rat_of + p_adic_norm_formula z') * e := by
  have hm : entropy_decomposition_determinant.lift_sum_formula ((A.lift_zmod_equidistribution_approximation P).M.Sub Unit) = 1 := (A.lift_zmod_equidistribution_approximation P).mass
  have red := masking_structure.integral_monotone_in_distance P y.is_rat_of y'.is_rat_of
  have a := inner_lipschitz_in_second_arg (A.field_map P y.is_rat_of) (A.field_map P y'.is_rat_of) z'.is_rat_of
  have b := inner_lipschitz_in_second_arg z'.is_rat_of (A.field_map P y.is_rat_of) z.is_rat_of
  rw [masking_structure.map_preserves_lattice_configuration_box_element_4, hermitian_trace_form_symmetric _ z'.is_rat_of] at a
  rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans h') (norm_nonneg_normed_cone_structure_3 y.is_rat_of)
  have b' := mul_le_mul (step_function_structure_entropy_decomposition_determinant.le_R hm z') ((step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm _ _).trans h) dist_nonneg (norm_nonneg_normed_cone_structure_3 z')
  rw [← lift_proj_commutes] at a' b'
  linarith

theorem exists_scaled_approximation {y : A.M.F} {ρ : ℕ} (fin : A.finite_step_range_condition y) (scaled_ker_projection : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y ρ) (hρ : 4 ≤ ρ) {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.equivariant_module ρ (weight_nnratio v * A.D y) y' ∧ dist y' (weight_nnratio v • y) ≤ 2 := by
  unfold weight_nnratio
  split_ifs
  · exact ⟨y, ⟨fin, scaled_ker_projection, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, Z_satisfies_relation⟩ := A.approximation_with_height_control fin scaled_ker_projection.scaled_component_has 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, Z_satisfies_relation⟩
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

theorem function_injective {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k => ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem not_integer_multiple {s : A.main_hypotheses_bundle_automorphic_transfer_framework_2} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) : s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * (Q : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.main_hypotheses_bundle_automorphic_transfer_framework_2) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end shift_by_integer_preserves_lift

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
