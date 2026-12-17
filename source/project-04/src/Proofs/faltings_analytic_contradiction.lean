module
public import Proofs.j_invariant_height_bound_4
public import Proofs.density_contradiction

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open Real

theorem analytic_contradiction {p A d h P R D : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A)
    (hp : A ^ 600 < p) (hh : 0 ≤ h) (h_log_height_sum : h + 1 ≤ 3600 * (1 + A * (1 + D)) * log p)
    (hdisc : D ≤ d * R + d ^ 2 * log d)
    (h_diff_det_hyp : R ≤ log (6 * p) + d * P + 2 * d ^ 2 * log p +
      10 ^ 33 * d ^ 6 * (h + log p ^ 3) / p ^ (1 / 4 : ℝ))
    (degree_bound_eq_3 : P ≤ 2 / (p + 1) * h + 80) (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False :=
  density_hypothesis_contradiction hd hA hp hh (height_bound_inequality_j_invariant_torsion hd hA hp hh h_log_height_sum hdisc h_diff_det_hyp degree_bound_eq_3) himage

end valuation_height_bounds_4.entropy_structure
