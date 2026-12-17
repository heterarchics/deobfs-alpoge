module
public import Proofs.weighted_integral_sum_bounds
public import Proofs.sieve_count_bounds
public import Proofs.inner_product_boxplus_ops
public import Proofs.inner_product_identities

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem cone_entropy_inequality {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc β q b) (hc : w.supported_by_K_only ≤ sc.T) (torsion_character_quotient_representation : w.field_sieve_data sc β exponent_bound a) (s : ℝ≥0) {Z X : product_finite_type → vec_mod_q w.D q}
    {U₀ : product_finite_type → vec_mod_q w.D exponent_bound} (hZU : uniform_random_variable (shifted_pair Z U₀)) (hX : uniform_random_variable X) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (twist_diff_prob : probability_x (fun o => w.twisted_module_map β X o ≠ w.twisted_module_map β Z o + w.twisted_module_map β U₀ o) ≤ τ₀) :
    s * weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 10000 * s * √sc.T * (sc.e + entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      inner_product_form (J.Y X) (s • torsion_character_quotient_representation.Y U₀ ⊞₂ s • kernel_quotient_path_construction w.W Z) := by
  rw [← inner_product_identities.smul_dist_add, inner_product_identities.inner_smul_right_normed_cone_structure]
  have key := w.main_counting_lower_bound J hc torsion_character_quotient_representation hZU hX h_tau0_nonneg twist_diff_prob
  have hφ : 0 ≤ entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.chain_edge_lengths_positive.le hφ)
  calc (s : ℝ) * weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 10000 * s * √sc.T * (sc.e + entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 1000 * √sc.T * (sc.e + entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * inner_product_form (J.Y X) (torsion_character_quotient_representation.Y U₀ ⊞₂ kernel_quotient_path_construction w.W Z) := mul_le_mul_of_nonneg_left key s.2

end additive_combinatorics_sieve.Field.field_galois_approximation
