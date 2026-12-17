import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dirichlet_series_mangoldt

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

noncomputable section

def explicit_bound_expression (l n x : ℝ) : ℝ :=
  (√x * (l * (4 / 25 * Real.log x + 5 / 2) +
        n * (Real.log x ^ 2 / 25 + 3 / 10 * Real.log x + 13 / 2) + 6) +
      (l + n + 1) * (Real.log x ^ 2 / 50 + 16 / 5 * Real.log x + 20) +
      n * (7 / 5 * √x + 2 * x ^ (1 / 3 : ℝ) * Real.log x)) / Real.log x +
    33 * n + 2 / 25 * n * √x +
    (4 / 25 * l + 3 / 10 * n) * (4 * √x / Real.log x + 2 * x ^ (1 / 4 : ℝ) / Real.log 16) +
    (5 / 2 * l + 8 * n + 6) *
      (8 * √x / Real.log x ^ 2 + 2 * x ^ (1 / 4 : ℝ) / Real.log 16 ^ 2) +
    11 / 5 * n * x ^ (1 / 3 : ℝ) +
    (l + n + 1) * (Real.log (x / 16) / 50 + 16 / 5 * Real.log (Real.log x / Real.log 16) +
      20 / Real.log 16) + 3

end

end zeta_zero_counting_bounds
end invariant_function_structure
