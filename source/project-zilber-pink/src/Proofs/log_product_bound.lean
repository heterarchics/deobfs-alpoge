module

public import Proofs.sieve_mass_height_bound
public import Proofs.exponential_sum_evaluation

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3

theorem log_product_nonneg_bilinear_height_log_bound (a b c : ℕ) : 0 ≤ Real.log ((a : ℝ) * b * c) := by
  have h : ((a : ℝ) * b * c) = ((a * b * c : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

end additive_combinatorics_sieve.entropy_admissibility
