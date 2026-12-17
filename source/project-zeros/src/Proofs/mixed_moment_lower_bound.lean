module
public import Proofs.weighted_integral_cone
public import Proofs.counting_lower_bound

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem cone_entropy_inequality {sc : sieve_parameter_context} {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {b a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q b)
    (torsion_character_quotient_representation : w.field_sieve_data sc exponent_bound a) (s : ℝ≥0) {Z X : product_finite_type → ZMod q} {U₀ : product_finite_type → ZMod exponent_bound} (hZU : uniform_random_variable (shifted_pair Z U₀))
    (hX : uniform_random_variable X) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4) (twist_diff_prob : probability_x (fun ω => lift_vec_to_O X ω ≠ lift_vec_to_O Z ω + lift_vec_to_O U₀ ω) ≤ τ₀) :
    s * weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 10000 * s * √sc.T * (sc.e + entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      inner_product_form (J.Y X) (s • torsion_character_quotient_representation.Y U₀ ⊞₂ s • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
  rw [← inner_product_identities.smul_dist_add, inner_product_identities.inner_smul_right_normed_cone_structure]
  have key := w.main_counting_lower_bound J torsion_character_quotient_representation hZU hX h_tau0_nonneg twist_diff_prob
  have hφ : 0 ≤ entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.chain_edge_lengths_positive.le hφ)
  calc (s : ℝ) * weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 10000 * s * √sc.T * (sc.e + entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 1000 * √sc.T * (sc.e + entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * inner_product_form (J.Y X) (torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z) := mul_le_mul_of_nonneg_left key s.2

end additive_combinatorics_sieve
