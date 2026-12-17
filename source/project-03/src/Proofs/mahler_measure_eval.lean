module
public import Proofs.mahler_measure_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open Polynomial

private theorem eval_le_mahler_measure_bound (q : ℂ[X]) (a : ℂ) :
    ‖q.eval a‖ ≤ (1 + ‖a‖) ^ q.natDegree * q.mahlerMeasure := by
  rw [eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * a ^ i‖
      ≤ ∑ i ∈ Finset.range (q.natDegree + 1), ‖q.coeff i * a ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (q.natDegree + 1),
          ((q.natDegree.choose i : ℝ) * q.mahlerMeasure) * ‖a‖ ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (norm_coeff_le_choose_mul_mahlerMeasure i q) (by positivity)
    _ = (1 + ‖a‖) ^ q.natDegree * q.mahlerMeasure := by
        rw [add_comm 1 ‖a‖, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_pow, mul_one]
        ring

theorem secondary_main_theorem_height_and_lattice_definitions : root_evaluation_bound := by
  intro k P hk a β hβ
  have he : ∀ x : ℂ, Polynomial.aeval x P = (P.map (Int.castRingHom ℂ)).eval x := fun x => by
    rw [aeval_def, eval_map, algebraMap_int_eq]
  rw [he] at hβ ⊢
  set p := P.map (Int.castRingHom ℂ) with hp
  set q := p /ₘ (X - C β) with hq
  have hfac : (X - C β) * q = p := mul_divByMonic_eq_iff_isRoot.mpr hβ
  have homogeneous_form_eval_diophantine_approximation_main_2 : p.eval a = (a - β) * q.eval a := by
    rw [← hfac, eval_mul, eval_sub, eval_X, eval_C]
  have hM : q.mahlerMeasure ≤ p.mahlerMeasure := by
    rw [← hfac, mahlerMeasure_mul, mahlerMeasure_X_sub_C]
    exact le_mul_of_one_le_left (mahlerMeasure_nonneg _) (le_max_left _ _)
  have total_coeff_degree : q.natDegree ≤ k := by
    rw [hq, natDegree_divByMonic p (monic_X_sub_C β)]
    exact (Nat.sub_le _ _).trans (natDegree_map_le.trans hk)
  have h1 := le_max_left 1 ‖a‖
  have h2 := le_max_right 1 ‖a‖
  have house_pow_le_pow_house : (1 + ‖a‖) ^ q.natDegree ≤ (2 * max 1 ‖a‖) ^ k :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) total_coeff_degree)
  rw [homogeneous_form_eval_diophantine_approximation_main_2, norm_mul]
  calc ‖a - β‖ * ‖q.eval a‖ ≤ ‖a - β‖ * ((1 + ‖a‖) ^ q.natDegree * q.mahlerMeasure) :=
        mul_le_mul_of_nonneg_left (eval_le_mahler_measure_bound q a) (norm_nonneg _)
    _ ≤ ‖a - β‖ * ((2 * max 1 ‖a‖) ^ k * p.mahlerMeasure) :=
        mul_le_mul_of_nonneg_left (mul_le_mul house_pow_le_pow_house hM (mahlerMeasure_nonneg _) (by positivity))
          (norm_nonneg _)
    _ = ‖a - β‖ * 2 ^ k * max 1 ‖a‖ ^ k * p.mahlerMeasure := by
        rw [mul_pow]
        ring

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
