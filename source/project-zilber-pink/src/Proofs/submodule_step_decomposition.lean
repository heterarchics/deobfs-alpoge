import Proofs.padic_valuation_height_bound
import Proofs.step_function_integration_2
import Proofs.bounded_step_function_props

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms entropy_decomposition_determinant.matrix_step_filtration_foundations

namespace padic_valuation_bound_summed

variable (A : masking_structure) {k : ℕ} (E : A.B.bounded_matrix_family k)

theorem b_trivial_submodule_zero (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.prime_eval_at_point ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [structure_tate_data.prime_eval_at_point, A.B.uniform_avg_eq, (A.filter_add_step ℓ).lattice_map_bot_is_bot, ring_like_structure_on_relation.height_of_bot_is_zero n.pt.2]

theorem valuation_annihilator_element_zero (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.filter_add_step ℓ).atom_2 n = 0) :
    A.B.prime_eval_at_point ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ring_like_structure_on_relation.height_of_full_pow (ι := Unit) n.pt.2
  rw [ring_like_structure_on_relation.sub_pow_unit_eq_id] at top
  rw [structure_tate_data.prime_eval_at_point, A.B.uniform_avg_eq, (A.filter_add_step ℓ).matrix_sub_top_eq_pow, top]
  exact mul_eq_zero_of_right _ hn

theorem b_decomposition_as_sum (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : is_step_function_matrix_step_filtration_foundations y R) {n : A.X ℓ} (hn : (A.filter_add_step ℓ).atom_2 n = 0) :
    (A.filter_add_step ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.prime_eval_at_point ℓ (y.step i) n := by
  rw [(A.filter_add_step ℓ).b_as_integral_over_steps y ((bounded_at_one_iff.2 hy).step_property_implies_finite_step_range one_pos) n hn]
  simp only [← A.B.uniform_avg_eq]
  exact hy.integral_equals_finite_sum (fun S => A.B.prime_eval_at_point ℓ S n) (b_trivial_submodule_zero A ℓ n) (valuation_annihilator_element_zero A ℓ hn)

theorem ev_pairing_matrix_identity (u : ℤ) (e : ℕ) : matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev u e) = row_vector_from_pair ((u : A.F), 1) e := by
  ext r i
  simp [row_vector_from_pair]

theorem sum_reindex_interval_to_range (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.is_real_vector : ℤ)) E.is_real_vector, f (E.property_R_monotone_with_params i) =
    ∑ e ∈ Finset.range (2 * E.is_real_vector), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.is_real_vector - i).toNat) (fun e => E.is_real_vector - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_E_formula : ∑ e ∈ Finset.range (2 * E.is_real_vector), E.t_pow_r_eq (e + 1) = E.is_real_vector + ∑ v, (E.z v).step_mean := by
  have cubic_growth_bound := E.degree_of_module_equals_linear_plus_sum 0
  have zero : finite_strict_complete_distance.theta_log_map (E.atom_collection 0) = 0 := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_eq_of_isEmpty (E.atom_collection 0) ⊥, finite_strict_complete_distance.rank_bot_zero]
  rw [zero_add (2 * E.is_real_vector)] at cubic_growth_bound
  refine (Finset.sum_range_sub (fun e => finite_strict_complete_distance.theta_log_map (E.atom_collection e)) _).trans ?_
  rw [zero, cubic_growth_bound, A.lift_sum_formula, Finset.sum_add_distrib]
  simp [matrix_step_function_data_structure.is_real_vector, add_comm]

theorem zero_level (z : A.M.F) (R : ℕ) : (E.make_bound_element 0).local_energy_density 1 z R = 0 := by
  have e : E.make_bound_element 0 = integral_element_structure.const ⊥ := integral_element_structure.ext (funext fun e' => (E.diag_zero_eq_bot e').trans (integral_element_structure.const_bot_eval_is_bot e').symm)
  rw [e, integral_element_structure.local_energy_density, integral_element_structure.const_theta_identity _ (by simp), integral_element_structure.const_step_size_eq_norm_S, pi_bot_x, bot_inf_eq, finite_strict_complete_distance.rank_bot_zero, finite_strict_complete_distance.rank_bot_zero,
    mul_zero, sub_zero]

theorem stabilizes {z : A.M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) {e : ℕ} (he : 2 * E.is_real_vector < e) :
    (E.make_bound_element e).local_energy_density 1 z R = z.step_mean := by
  have top : E.make_bound_element e = integral_element_structure.const ⊤ := integral_element_structure.ext (funext fun e' => (E.diag_eq_top_when_large he e').trans (integral_element_structure.const_top_eval e').symm)
  rw [top, integral_element_structure.local_energy_density, integral_element_structure.const_theta_identity _ (by simp), integral_element_structure.const_step_size_eq_norm_S, pi_map_top, top_inf_eq, reverse_window_sequence, card_pi_unit_eq_sum,
    Fin.sum_univ_eq_sum_range fun i => finite_strict_complete_distance.theta_log_map (z.step (R - i)), ← hz.eq_integral_step, finite_strict_complete_distance.lift_sum_formula, add_sub_cancel_right]

theorem operator_sum_decomposition {z : A.M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) : (E.h A.lift_sum_formula).local_energy_density 1 z R =
    ∑ e ∈ Finset.range (2 * E.is_real_vector), (E.make_bound_element (e + 1)).local_energy_density 1 z R - E.is_real_vector * z.step_mean := by
  have ae : (fun a : ℝ => (E.make_bound_element (E.property_R_monotone_with_params a)).local_energy_density 1 z R - if a < 0 then z.step_mean else 0) =ᵐ[volume]
      fun a => (E.make_bound_element (E.property_R_monotone_with_params a)).local_energy_density 1 z R - if a ≤ 0 then z.step_mean else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.is_real_vector : ℤ)) E.is_real_vector, (if (i : ℝ) ≤ 0 then z.step_mean else 0) = E.is_real_vector * z.step_mean := by
    have : (Finset.Ioc (-(E.is_real_vector : ℤ)) E.is_real_vector).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.is_real_vector : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_of_step_function_via_riemann_sum one_pos (r := E.is_real_vector) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_reindex_interval_to_range A E fun e => (E.make_bound_element e).local_energy_density 1 z R]
  · simp only [div_one, one_mul, matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.is_real_vector : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [stabilizes A E hz (by rw [matrix_step_function_data_structure.property_R_monotone_with_params]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.is_real_vector : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.property_R_monotone_with_params a = 0 by rw [matrix_step_function_data_structure.property_R_monotone_with_params]; omega, zero_level,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end padic_valuation_bound_summed

open padic_valuation_bound_summed in
theorem main_result_from_hypothesis_degree_bound_main_theorems (h : padic_valuation_bound_per_level) : padic_valuation_bound_summed := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have scaled_ker_projection := E.bound_at_infinity hoff.1
  rw [E.step_id_on_valid hoff] at scaled_ker_projection
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.is_real_vector)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [b_decomposition_as_sum A ℓ scaled_ker_projection ((A.filter_add_step ℓ).g_lipschitz_and_bilinear_bound _ 0).2.1]
  simp only [E.step_map_divisor_eval hoff, ← ev_pairing_matrix_identity]
  rw [sum_reindex_interval_to_range A E fun e => A.B.prime_eval_at_point ℓ ((E.atom_collection e).map (matrix_map_int_to_ring A.F (padic_matrix_height_bounds.ev u e))) _, operator_sum_decomposition A E hz, sum_to_real]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_E_formula A E]
  ring

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
