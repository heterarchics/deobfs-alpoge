module
public import Proofs.weighted_integral_bounds
public import Proofs.sieve_inner_product_bounds
public import Proofs.inner_product_boxplus_ops
public import Proofs.inner_product_identities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem cone_entropy_inequality {sc : sieve_parameter_context} {β : L ≃ₐ[ℚ] L} {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {b a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc β q b) (hc : w.supported_by_K_only ≤ sc.T) (torsion_character_quotient_representation : w.field_sieve_data sc β exponent_bound a) (s : ℝ≥0) {Z X : saturation_set → uniform_ball w.D q}
    {U₀ : saturation_set → uniform_ball w.D exponent_bound} (hZU : proper_analytic_action_data (pair_height_add Z U₀)) (hX : proper_analytic_action_data X) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4)
    (twist_diff_prob : probability_x (fun o => w.twisted_module_map β X o ≠ w.twisted_module_map β Z o + w.twisted_module_map β U₀ o) ≤ τ₀) :
    s * weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 10000 * s * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      fin_sum_inclusion (J.Y X) (s • torsion_character_quotient_representation.Y U₀ ⊞₂ s • gamma_condition w.W Z) := by
  rw [← inner_product_identities.box_equivariant, inner_product_identities.inner_smul_right_normed_cone_structure]
  have key := w.main_counting_lower_bound J hc torsion_character_quotient_representation hZU hX h_tau0_nonneg twist_diff_prob
  have hφ : 0 ≤ mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.chain_edge_lengths_positive.le hφ)
  calc (s : ℝ) * weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 10000 * s * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 1000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * fin_sum_inclusion (J.Y X) (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.W Z) := mul_le_mul_of_nonneg_left key s.2

end additive_combinatorics_sieve.Field.field_galois_approximation
