module

public import Proofs.diophantine_approximation_stability
public import Proofs.divisor_power_existence
public import Proofs.entropy_approximation_bound
public import Proofs.transference_entropy_bound
public import Proofs.entropy_sieve_approximation
public import Proofs.zmod_sieve_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace approximation_transfer

theorem pairing_bound_sum : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → bounded_measurable_function L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (b i) (q i)) → (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (c i) (q i)) → (∀ i, E.closeness_condition m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.good_norm_condition m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → E.family_independence X →
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 b q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 c q X)) ≤ ∑ i, automorphism_family_weight m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := entropy_sieve_approximation.entropy_approximation_bound_entropy_sieve_approximation (L := L) κ (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := entropy_sieve_approximation.transference_entropy_bound (L := L) κ (k + 1)
  obtain ⟨c₃, h₃⟩ := entropy_sieve_approximation.main_approximation_error_bound_entropy_sieve_approximation (L := L) κ (k + 1)
  obtain ⟨c₄, h₄⟩ := entropy_sieve_approximation.multidim_sieve_bound (L := L) κ (k + 1)
  refine ⟨k₂, max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r b c q _ X hι hr hb hc chi_exists depth_bound_hypothesis htop left_kernel_of_one_minus_eps
  obtain ⟨D, H, hU⟩ := entropy_sieve_approximation.exists_power_r_divisors E r q X left_kernel_of_one_minus_eps
  have e₁ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc depth_bound_hypothesis
    htop hU
  have e₂ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r b c q X D H hι hr hb hc chi_exists
    depth_bound_hypothesis htop hU
  have e₃ := h₃ E (hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc depth_bound_hypothesis
    htop hU
  have e₄ := h₄ E (hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))) m r b c q X D H hι hr hb hc depth_bound_hypothesis
    htop hU
  have jac_det_field : (0 : ℝ) < E.Z := by linarith [E.lower_bound_z]
  have h_set_eq_2 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos jac_det_field k)
  have h_char_eval : E.Z⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.lower_bound_z])
  have one_point_weighted_sum_probabilistic_independence_bounds : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    nlinarith
  linarith

end approximation_transfer

end spectral_character_approximation.main_structure_spectral_character_approximation

end
