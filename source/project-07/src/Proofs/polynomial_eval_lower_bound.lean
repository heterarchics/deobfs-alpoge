module
public import Mathlib

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace directional_derivative_iterative_bound
open scoped Polynomial

theorem polynomial_eval_lower_bound_directional_derivative_iterative_bound (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ e R : ℝ, 0 < e ∧ 1 ≤ R ∧ ∀ t : ℝ, R ≤ |t| → e * |t| ^ p.natDegree ≤ |p.eval t| := by
  classical
  have ha0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have ha : 0 < |p.leadingCoeff| := abs_pos.mpr ha0
  set S := ∑ i ∈ Finset.range p.natDegree, |p.coeff i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨|p.leadingCoeff| / 2, max 1 (2 * S / |p.leadingCoeff|), by positivity,
    le_max_left _ _, fun t ht => ?_⟩
  have height_eq_one_when_in_ring : 1 ≤ |t| := (le_max_left _ _).trans ht
  have height_of_finite_family_nonneg : 0 < |t| := one_pos.trans_le height_eq_one_when_in_ring
  have htS : 2 * S ≤ |p.leadingCoeff| * |t| := by
    have h := (le_max_right _ _).trans ht
    rw [div_le_iff₀ ha] at h
    linarith
  set r := ∑ i ∈ Finset.range p.natDegree, p.coeff i * t ^ i with hr
  have heval : p.eval t = p.leadingCoeff * t ^ p.natDegree + r := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, hr]
    rfl
  have hr_le : |r| * |t| ≤ S * |t| ^ p.natDegree := by
    calc |r| * |t| ≤ (∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |t| ^ i) * |t| := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_pow]
      _ = ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |t| ^ (i + 1) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.range p.natDegree, |p.coeff i| * |t| ^ p.natDegree := by
          refine Finset.sum_le_sum fun i hi => ?_
          gcongr
          exact Finset.mem_range.mp hi
      _ = S * |t| ^ p.natDegree := by rw [hS, Finset.sum_mul]
  have norm_inv_two_real_le_one : |r| ≤ |p.leadingCoeff| / 2 * |t| ^ p.natDegree := by
    refine le_of_mul_le_mul_right ?_ height_of_finite_family_nonneg
    calc |r| * |t| ≤ S * |t| ^ p.natDegree := hr_le
      _ ≤ (|p.leadingCoeff| * |t| / 2) * |t| ^ p.natDegree := by gcongr; linarith
      _ = |p.leadingCoeff| / 2 * |t| ^ p.natDegree * |t| := by ring
  have log_bound : |p.leadingCoeff * t ^ p.natDegree| - |r| ≤ |p.eval t| := by
    rw [heval]
    simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (p.leadingCoeff * t ^ p.natDegree) (-r)
  rw [abs_mul, abs_pow] at log_bound
  linarith

end directional_derivative_iterative_bound
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
