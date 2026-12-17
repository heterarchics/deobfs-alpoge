module
public import Proofs.field_step_inequality

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field.main_existence_theorem

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem lattice_point_bound (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : linear_recurrence_and_polynomial_bounds p M} (hfin : hb.martingale_integrable)
    {D m o₁ o₂ θ offset_bound exists_gamma_beta_factorization S : ℝ} (h0 : D + t * m - o₁ ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension ((0 : K) : OnePoint K) (t • F) hb + exists_gamma_beta_factorization)
    (hw : inner_product_form (hb.support_pair w) F ≤ m + θ) (main_theorem_assembly_3 : hb.sup_value + S ≤ D + o₂) (hS : offset_bound ≤ S) :
    offset_bound ≤ exists_gamma_beta_factorization + o₁ + o₂ + t * θ := by
  have h1 := field_step_inequality p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : inner_product_form (hb.support_pair w) (t • F) = t * inner_product_form (hb.support_pair w) F := inner_smul_right_normed_cone_structure _ _ _
  have h3 : (t : ℝ) * inner_product_form (hb.support_pair w) F ≤ t * (m + θ) := mul_le_mul_of_nonneg_left hw t.2
  nlinarith

end spectral_character_approximation.lattice_approximation_and_height_bounds
