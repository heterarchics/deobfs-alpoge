module

public import Proofs.weighted_smul_module

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution.distance_squared_bound_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution spectral_character_approximation.sieve_equidistribution.weighted_module_construction

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem distance_squared_bound {P : Nat.Primes} {Γ : Type} {Z : product_finite_type → Γ} {x t ρ : (w.A.res P).M.F} (hρ : stabilizer_of_coloring Z ρ)
    {ε m : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hm : 0 ≤ m) (hp : dist (preserves_truncation Z x) t ≤ ε)
    (hx : dist x ρ ≤ m + 4 * ε) (hxn : norm_from_origin t ^ 2 + m ^ 2 - 2 * ε * m ≤ norm_from_origin x ^ 2) :
    dist ρ t ^ 2 ≤ 20 * ε * (m + norm_from_origin t + 1) := by
  have hc := fixed_set_of_cocycle_nonempty_closed (X := (w.A.res P).M.F) Z
  obtain ⟨-, -, -, -, h5⟩ := projection_properties_probabilistic_independence_bounds_3 hc.1 hc.2 x
  have key := h5 ρ hρ
  have poly_map_exists : preserves_truncation Z x = katet_metric_space.proj {y | stabilizer_of_coloring Z y} x := rfl
  rw [← poly_map_exists, show inner_product_form x ρ = (norm_from_origin x ^ 2 + norm_from_origin ρ ^ 2 - dist x ρ ^ 2) / 2 from rfl] at key
  set p := preserves_truncation Z x with min_fac_def
  have hpn : norm_from_origin p ≤ norm_from_origin t + ε := by
    have := dist_triangle p t 0
    simp only [norm_from_origin] at *
    linarith
  have hpn0 : 0 ≤ norm_from_origin p := dist_nonneg
  have h_norm_nonneg_4 : 0 ≤ norm_from_origin t := dist_nonneg
  have moller_character_formula : 0 ≤ dist x ρ := dist_nonneg
  have modular_difference_expression_derivative : dist x ρ ^ 2 ≤ (m + 4 * ε) ^ 2 := pow_le_pow_left₀ moller_character_formula hx 2
  have hp2 : norm_from_origin p ^ 2 ≤ (norm_from_origin t + ε) ^ 2 := pow_le_pow_left₀ hpn0 hpn 2
  have ha : dist ρ p ^ 2 ≤ 2 * ε * norm_from_origin t + 10 * ε * m + 17 * ε ^ 2 := by nlinarith
  have distance_triangle_ineq := dist_triangle ρ p t
  have corollary_Q : 0 ≤ dist p t := dist_nonneg
  have ha0 : 0 ≤ dist ρ p := dist_nonneg
  have hsq : dist ρ t ^ 2 ≤ 2 * dist ρ p ^ 2 + 2 * ε ^ 2 := by
    have h1 : dist ρ t ^ 2 ≤ (dist ρ p + dist p t) ^ 2 := pow_le_pow_left₀ dist_nonneg distance_triangle_ineq 2
    nlinarith [sq_nonneg (dist ρ p - dist p t)]
  nlinarith

end spectral_character_approximation.sieve_equidistribution.distance_squared_bound_2
