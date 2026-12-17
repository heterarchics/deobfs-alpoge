module

public import Proofs.pigeonhole_mod_lift
public import Proofs.weight_pushforward_bijectivity
public import Proofs.fiber_card_zmod_bounds
public import Proofs.double_shift_contraction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {q₁ q₁' : σ → ℕ} [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def pair_componentwise_add (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
    (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (zmod_shift_add a.1 d.1, zmod_shift_add a.2 d.2)

theorem leq_preserved_under_scaling (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (η : approximation_data_field_sieve_construction w (∀ α, ZMod (q₁ α))) {δ : ℝ}
    (h : Le zmod_shift_add y η δ) (hT : sieve_condition sc) :
    Le zmod_shift_add (scale_tower θ y) (scale_tower θ η) (δ + sieve_decay_power sc 3) := by
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have h_sum_bound_3 : 0 ≤ sieve_decay_power sc 3 := by
    unfold sieve_decay_power
    exact Real.rpow_nonneg valuation_subring_integral _
  exact le_monotone_in_delta (le_truncation h θ) (by linarith)

theorem inverse_power_bounds_zmod_equidistribution_main (hT : sieve_condition sc) : 0 ≤ (sc.T ^ 9)⁻¹ ∧ (sc.T ^ 9)⁻¹ ≤ 1 ∧ 0 ≤ sieve_decay_power sc 3 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := le_trans zero_le_one analytic_approx
  refine ⟨inv_nonneg.mpr (pow_nonneg valuation_subring_integral 9), inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx), ?_⟩
  unfold sieve_decay_power
  exact Real.rpow_nonneg valuation_subring_integral _

theorem leq_projection_error_bound (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (η : approximation_data_field_sieve_construction w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le zmod_shift_add y η δ) (infimum_related_value : valuation_ordering_property y S Λ e) (hT : sieve_condition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_in_weight_le : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_q1_bound : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le zmod_shift_add (injective_reindex 1 q' y) (injective_reindex 1 q₁' η) (δ + e + Λ * sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) S + sieve_decay_power sc 3) := by
  obtain ⟨h0, h1, h_sum_bound_3⟩ := inverse_power_bounds_zmod_equidistribution_main hT
  exact le_monotone_in_delta (weight_pushforward_bijectivity.le_single_bound_swapped h infimum_related_value h0 h1
    (fiber_cardinality_covering_bounds.zmod_product_covering_bound_1 (q := q) hT hσ h_in_weight_le h_q1_bound)) (by linarith)

theorem leq_scaled_projection_error_bound (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (η : approximation_data_field_sieve_construction w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le zmod_shift_add y η δ) (infimum_related_value : valuation_ordering_property y S Λ e) (hT : sieve_condition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_in_weight_le : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_q1_bound : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le zmod_shift_add (push_product_fst_snd θ q' y) (push_product_fst_snd θ q₁' η) (δ + e + Λ * sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) S + sieve_decay_power sc 3) := by
  obtain ⟨h0, h1, h_sum_bound_3⟩ := inverse_power_bounds_zmod_equidistribution_main hT
  exact le_monotone_in_delta (weight_pushforward_bijectivity.le_single_bound_theta θ h infimum_related_value h0 h1
    (fiber_cardinality_covering_bounds.zmod_product_covering_bound_2 (q := q) hT hσ h_in_weight_le h_q1_bound)) (by linarith)

theorem leq_pair_projection_error_bound (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (η : approximation_data_field_sieve_construction w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le zmod_shift_add y η δ) (infimum_related_value : valuation_ordering_property y S Λ e) (hT : sieve_condition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_in_weight_le : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_q1_bound : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le pair_componentwise_add (lift_to_product_zmod θ q' y) (lift_to_product_zmod θ q₁' η) (δ + e + Λ * sqrt_three_tau_power_plus_tau_h ((sc.T ^ 9)⁻¹) S + sieve_decay_power sc 3) := by
  obtain ⟨h0, h1, h_sum_bound_3⟩ := inverse_power_bounds_zmod_equidistribution_main hT
  exact le_monotone_in_delta (weight_pushforward_bijectivity.le_product_bound_theta2 θ h infimum_related_value h0 h1
    (fiber_cardinality_covering_bounds.zmod_product_covering_bound_2 (q := q) hT hσ h_in_weight_le h_q1_bound)) (by linarith)

theorem existence_of_good_zeta {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (a α)) (ζ' : ∀ α, structure_with_cell_distance_bound w sc (q' α) (a α)) (hζ : ∀ α, approximation_structure_zmod_equidistribution_main (ζ α))
    (hζ' : ∀ α, approximation_structure_zmod_equidistribution_main (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.field_sieve_data sc (Q α) (a α)) :
    corner_distance_structure (lift_to_product_zmod θ q' (perturbed_element_construction θ id (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)))
      (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.scaled_cycle θ) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction)) (sieve_decay_power sc 3 * √(Fintype.card σ)) :=
  double_shift_contraction.existence_of_good_zeta hθ₀ hθ hT hσ ζ ζ' hζ hζ' hq hQ pair_second_component _J

end spectral_character_approximation.zmod_equidistribution_main
