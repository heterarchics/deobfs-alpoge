module
public import Proofs.torsion_bound_weierstrass
public import Proofs.truncated_poly_valuation

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open Polynomial

private lemma quotient_eval_bound_at_root {p : ℂ[X]} (x : ℂ) (k : ℕ) (B : ℝ)
    (log_height_division_bound : (X - C x) ^ k ∣ p) (h_deriv_bound_8 : ∀ u : ℂ, ‖u - x‖ = 1 → ‖p.eval u‖ ≤ B) :
    ‖(p /ₘ (X - C x) ^ k).eval x‖ ≤ B := by
  have h_nat_degree_bound_2 : ((X - C x) ^ k).Monic := (monic_X_sub_C x).pow k
  have hp : (X - C x) ^ k * (p /ₘ (X - C x) ^ k) = p := by
    have h := modByMonic_add_div p ((X - C x) ^ k)
    rwa [(modByMonic_eq_zero_iff_dvd h_nat_degree_bound_2).2 log_height_division_bound, zero_add] at h
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball x 1)
    Metric.isBounded_ball (Polynomial.differentiable _).diffContOnCl ?_
    (subset_closure (Metric.mem_ball_self one_pos))
  intro u hu
  rw [frontier_ball x one_ne_zero, mem_sphere_iff_norm] at hu
  have h := h_deriv_bound_8 u hu
  rw [← hp, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow, hu, one_pow,
    one_mul] at h
  exact h

private lemma power_inequality_bound_j_invariant_torsion {t M : ℝ} (d : ℕ) (hM : 0 ≤ M) (ht : 2 * d * M < t) :
    (t + M) ^ d < 2 * t ^ d := by
  have height_of_finite_family_nonneg : 0 < t := lt_of_le_of_lt (by positivity) ht
  have h_tm_bound : 0 < t + M := by linarith
  set a := M / (t + M) with ha
  have ha0 : 0 ≤ a := div_nonneg hM h_tm_bound.le
  have hda : (d : ℝ) * a < 1 / 2 := by
    rw [ha, mul_div_assoc', div_lt_iff₀ h_tm_bound]
    nlinarith
  have imaginary_part_inequality : a ≤ 1 := by
    rw [ha, div_le_one h_tm_bound]
    linarith
  have hb : 1 + (d : ℝ) * -a ≤ (1 + -a) ^ d := one_add_mul_le_pow (by linarith) d
  have hs : t = (1 + -a) * (t + M) := by
    rw [ha]; field_simp; ring
  have hpos : 0 < (t + M) ^ d := pow_pos h_tm_bound d
  calc (t + M) ^ d < 2 * ((1 + -a) ^ d * (t + M) ^ d) := by nlinarith
    _ = 2 * t ^ d := by rw [← mul_pow, ← hs]

theorem root_magnitude_bound_monic_poly {Q : ℂ[X][X]} (hQ : Q.Monic) (x : ℂ) (e : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (log_height_division_bound : ∀ i, (X - C x) ^ ((Q.natDegree - i) * e) ∣ Q.coeff i)
    (h_deriv_bound_8 : ∀ i (u : ℂ), ‖u - x‖ = 1 →
      ‖(Q.coeff i).eval u‖ ≤ (Q.natDegree.choose i : ℝ) * M ^ (Q.natDegree - i))
    (y : ℂ) (hy : (truncated_polynomial_transform Q x e).IsRoot y) : ‖y‖ ≤ 2 * Q.natDegree * M := by
  set d := Q.natDegree with hd
  set c : ℕ → ℂ := fun i => ((Q.coeff i) /ₘ (X - C x) ^ ((d - i) * e)).eval x with hc
  have hcd : c d = 1 := by
    simp only [hc, Nat.sub_self, zero_mul, pow_zero, divByMonic_one]
    rw [hd, hQ.coeff_natDegree, eval_one]
  have hcb : ∀ i, ‖c i‖ ≤ (d.choose i : ℝ) * M ^ (d - i) := fun i =>
    quotient_eval_bound_at_root x _ _ (log_height_division_bound i) (h_deriv_bound_8 i)
  have hsum : ∑ i ∈ Finset.range d, c i * y ^ i + y ^ d = 0 := by
    have h := hy.eq_zero
    simp only [truncated_polynomial_transform, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at h
    rw [Finset.sum_range_succ, ← hd] at h
    have h2 : ∑ i ∈ Finset.range d, c i * y ^ i + c d * y ^ d = 0 := h
    rwa [hcd, one_mul] at h2
  by_contra hlt'
  have hlt := not_le.mp hlt'
  set t := ‖y‖
  have hle : t ^ d ≤ ∑ i ∈ Finset.range d, (d.choose i : ℝ) * M ^ (d - i) * t ^ i := by
    have h1 : y ^ d = -∑ i ∈ Finset.range d, c i * y ^ i := by linear_combination hsum
    calc t ^ d = ‖y ^ d‖ := (norm_pow y d).symm
      _ = ‖∑ i ∈ Finset.range d, c i * y ^ i‖ := by rw [h1, norm_neg]
      _ ≤ ∑ i ∈ Finset.range d, ‖c i * y ^ i‖ := norm_sum_le _ _
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (hcb i) (by positivity)
  have exp_nilpotent_intertiner : ∑ i ∈ Finset.range d, (d.choose i : ℝ) * M ^ (d - i) * t ^ i + t ^ d =
      (t + M) ^ d := by
    rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one,
      mul_one, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have := power_inequality_bound_j_invariant_torsion d hM hlt
  linarith

end valuation_height_bounds_4.entropy_structure
