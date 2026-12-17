module
public import Proofs.weighted_integral_cone
public import Proofs.additive_combinatorics_sieve_5

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

variable (w : main_construction_data_additive_combinatorics_sieve)

theorem cone_entropy_inequality {sc : sieve_parameter_context} {q exponent_bound : ℕ} [NeZero q] [NeZero exponent_bound] {b a : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q b)
    (torsion_character_quotient_representation : w.field_sieve_data sc exponent_bound a) (s : ℝ≥0) {Z X : saturation_set → ZMod q} {U₀ : saturation_set → ZMod exponent_bound} (hZU : proper_analytic_action_data (pair_height_add Z U₀))
    (hX : proper_analytic_action_data X) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ ≤ 1 / 4) (twist_diff_prob : probability_x (fun ω => inv_apply_2 X ω ≠ inv_apply_2 Z ω + inv_apply_2 U₀ ω) ≤ τ₀) :
    s * weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 10000 * s * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) ≤
      fin_sum_inclusion (J.Y X) (s • torsion_character_quotient_representation.Y U₀ ⊞₂ s • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) := by
  rw [← inner_product_identities.box_equivariant, inner_product_identities.inner_smul_right_normed_cone_structure]
  have key := w.main_counting_lower_bound J torsion_character_quotient_representation hZU hX h_tau0_nonneg twist_diff_prob
  have hφ : 0 ≤ mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hpos : 0 ≤ (s : ℝ) * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T) :=
    mul_nonneg (mul_nonneg s.2 (Real.sqrt_nonneg _)) (add_nonneg sc.chain_edge_lengths_positive.le hφ)
  calc (s : ℝ) * weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 10000 * s * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)
      ≤ s * (weighted_integral_sum_additive_combinatorics_sieve sc.n b a - 1000 * √sc.T * (sc.e + mutual_info_fano_fintype (2 * τ₀ + 2 * sc.τ) sc.T)) := by nlinarith
    _ ≤ s * fin_sum_inclusion (J.Y X) (torsion_character_quotient_representation.Y U₀ ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) := mul_le_mul_of_nonneg_left key s.2

end additive_combinatorics_sieve
