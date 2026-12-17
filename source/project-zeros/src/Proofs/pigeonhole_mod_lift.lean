module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.lwe_rounding_error
public import Proofs.shear_matrix_equidistribution
public import Proofs.predicate_height_bounds
import Proofs.approximation_transfer_2
import Proofs.valuation_ordering_property
import Proofs.crt_and_log_bounds
import Proofs.tower_sieve_bounds
import Proofs.crt_convex_body_product
import Proofs.sieve_coefficient_transfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def lift_to_product_zmod (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    approximation_data_field_sieve_construction w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  scale_tower θ (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y)))

instance nezero_sum_elim_product_sum_tower_bounds (s : σ ⊕ σ) : NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def lift_to_sum_zmod (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    approximation_data_field_sieve_construction w (∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) :=
  preimage_2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (probabilistic_independence_bounds.equiv_is_valid _)
    (lift_to_product_zmod θ q' y)

private theorem proj_snd_factorization (θ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    product_structure_q_qprime θ q' y = perturbed_element_construction θ Prod.snd (preimage_2 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmod_shift_add a.1 a.2)
      (height_increment_crt.chinese_remainder_crt q') y) := rfl

theorem corner_distance_structure.lift_to_product_zmod (θ : ℝ≥0) {y y' : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {e : ℝ} (h : corner_distance_structure y y' e) :
    corner_distance_structure (zmod_equidistribution_main.lift_to_product_zmod θ q' y) (zmod_equidistribution_main.lift_to_product_zmod θ q' y') e := by
  have h1 : corner_distance_structure (product_structure_q_qprime θ q' y) (product_structure_q_qprime θ q' y') e := by
    rw [proj_snd_factorization, proj_snd_factorization]
    exact corner_distance_structure.perturbed_element_construction θ Prod.snd (corner_distance_structure.preimage_2 _ h)
  exact corner_distance_structure.scale_tower θ (corner_distance_structure.perturbed_element_construction θ Prod.fst (corner_distance_structure.single_step 2 Prod.fst Prod.snd h1))

theorem relation_transfer_with_bounds {S S₁ δ : ℝ} (hr : parameter_constraints_predicate_height_bounds S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : shift_invariance_bounds y R D o) :
    shift_invariance_bounds (lift_to_product_zmod θ q' y) (R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + (20 + 4 * θ) * δ) := by
  have hro : height_increment_crt.main_hypothesis_bundle_main_sieve_estimate S S₁ δ := ⟨hr.h_height_lower_bound_2, hr.s1_pow_eight_le_s,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.h_height_lower_bound_2]) (by linarith [hr.h_height_lower_bound_2])) hr.delta_lower_bound, hr.delta_le_one_3, hr.leaf_x⟩
  intro V hV
  obtain ⟨h1, h_eight_mul, hS, h_delta_nonneg_3, hinv, l_ne_one, -⟩ := hro.basic_open_set
  have hδ := hr.delta_lower_bound
  have hδ1 := hr.delta_le_one_3
  have nonvanishing_log_representation := hro.log_le_sqrt_bound
  have h4 := hro.log_bound_polynomial_dominates
  have hS₁ := hr.h_height_lower_bound_2
  have h_approx_cond_14 := composition_preserves_property_predicate_height_bounds (height_increment_crt.chinese_remainder_crt (q := q) q') V hV
  have hV1 : uniform_random_variable fun o => (V o).1 := composition_preserves_property_predicate_height_bounds prod_fst_is_valid V hV
  have hV2 : uniform_random_variable fun o => (V o).2 := composition_preserves_property_predicate_height_bounds prod_snd_is_valid V hV
  have integral_valued_implies_bounded_denominator := height_increment_crt.prod_zmod_moduli_at_least_one q
  have h_deriv_ne_zero := height_increment_crt.prod_zmod_moduli_at_least_one q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have h_l_ne_one : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg integral_valued_implies_bounded_denominator
  have h_log_two_2 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg h_deriv_ne_zero
  have jac_det_field : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have h_continuous_on_3 : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [uniform_random_variable.H hV1, height_increment_crt.card_pi_zmod_eq_prod]
    linarith
  have h_sub_map_le_sub : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [uniform_random_variable.H hV2, height_increment_crt.card_pi_zmod_eq_prod]
    linarith
  have special_repr_impl : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, height_increment_crt.card_pi_zmod_eq_prod, height_increment_crt.card_pi_zmod_eq_prod]
    exact hH
  have h_main_agr_result : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ h_delta_nonneg_3]; linarith)
  have h_siegel_exists : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have h_theta_bound_14 : 0 ≤ (θ : ℝ) * s := mul_nonneg h_siegel_exists (by linarith)
  have h_theta_sigma_nonneg : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg h_theta_bound_14 h_main_agr_result
  have h_sigma_fix : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) h_main_agr_result
  have h_delta_in_prime : 0 ≤ (θ : ℝ) * δ := mul_nonneg h_siegel_exists h_delta_nonneg_3.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have eta_le_one : δ / 8 ≤ 1 := by linarith
  have h_eta_in_set : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) h_eight_mul) hη
  have reduction_coordinate_height_dichotomy : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h_iter_le : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := height_increment_crt.height_increment_step hro (h _ h_approx_cond_14) hR (by linarith) θ hθ hZ2 hs hs₁ h_sub_map_le_sub h_eta_in_set eta_le_one
  have hA2 := height_increment_crt.height_increment_step hro hA1 (by linarith) (by linarith) 2 h_iter_le jac_det_field hs hs₁ h_continuous_on_3 h_eta_in_set eta_le_one
  rw [h2] at hA2
  have coeff_map_2 := height_increment_crt.height_increment_step hro hA2 (by linarith) (by linarith) 2 h_iter_le hZ2 hs hs₁ h_sub_map_le_sub h_eta_in_set eta_le_one
  rw [h2] at coeff_map_2
  have hfix := (perturbed_element_construction 2 Prod.snd (perturbed_element_construction 2 Prod.fst (product_structure_q_qprime θ q' y))).fix V hV
  have homogeneous_ideal_mem := height_increment_crt.tow_bound hro hη eta_le_one hV hfix 2 h_iter_le hs hs₁ special_repr_impl coeff_map_2 (by rw [h2]; linarith) (by linarith)
  rw [h2] at homogeneous_ideal_mem
  have ideal_to_etale := height_increment_crt.height_increment_step hro homogeneous_ideal_mem (by linarith) (by linarith) θ hθ jac_det_field hs hs₁ h_continuous_on_3 h_eta_in_set eta_le_one
  have perturbed_fix := (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y))).fix V hV
  have h_a_pow_bound := height_increment_crt.tow_bound hro hη eta_le_one hV perturbed_fix θ hθ hs hs₁ special_repr_impl ideal_to_etale (by linarith) (by linarith)
  exact main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono _ h_a_pow_bound (by linarith) (by linarith) (by linarith)

theorem smoothness_bound_preserved_under_modification {θ : ℝ≥0} (hθ : θ ≤ 1) {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : valuation_ordering_property y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    valuation_ordering_property (lift_to_product_zmod θ q' y) S (Λ + 20) e := by
  have kernel_nonzero_2 : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [height_increment_crt.card_pi_zmod_eq_prod, Real.log_prod (kernel_nonzero_2 q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [height_increment_crt.card_pi_zmod_eq_prod, Real.log_prod (kernel_nonzero_2 q')]
    exact hq'
  have h1 : valuation_ordering_property (product_structure_q_qprime θ q' y) S (Λ + 2 * θ) e := by
    rw [proj_snd_factorization]
    exact map_preserves_property_predicate_height_bounds θ Prod.snd hc' (pullback_predicate_height_bounds _ h)
  have h2 : valuation_ordering_property (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y)) S (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    translation_preserves_property 2 (map_preserves_property_predicate_height_bounds 2 Prod.snd hc' (map_preserves_property_predicate_height_bounds 2 Prod.fst hc h1))
  have h3 := translation_preserves_property θ (map_preserves_property_predicate_height_bounds θ Prod.fst hc h2)
  refine monotone_predicate_height_bounds_3 h3 ?_ le_rfl
  have h_theta_le_bound_2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

theorem main_pigeonhole_construction : ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → sieve_condition sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, structure_with_cell_distance_bound w sc (q α) (a α)) (h_cell_distance_bound_2 : ∀ α, structure_with_cell_distance_bound w sc (q α) fun m μ => min (a α m μ) θ)
      (h_shifted_approx_struct : ∀ α, structure_with_cell_distance_bound w sc (q' α) fun m μ => a α m μ - θ)
      (h_seminorm_choice : ∀ α, structure_with_cell_distance_bound w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, approximation_structure_zmod_equidistribution_main (ζ α)) → (∀ α, approximation_structure_zmod_equidistribution_main (h_cell_distance_bound_2 α)) → (∀ α, approximation_structure_zmod_equidistribution_main (h_shifted_approx_struct α)) → (∀ α, approximation_structure_zmod_equidistribution_main (h_seminorm_choice α)) →
    ∀ (h_seminorm_extension : ∀ α, structure_with_cell_distance_bound w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (h_choose_3 : ∀ α, structure_with_cell_distance_bound w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (h_seminorm_4 : ∀ α, structure_with_cell_distance_bound w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, approximation_structure_zmod_equidistribution_main (h_seminorm_extension α)) → (∀ α, approximation_structure_zmod_equidistribution_main (h_choose_3 α)) → (∀ α, approximation_structure_zmod_equidistribution_main (h_seminorm_4 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.field_sieve_data sc (Q α) (a α)) ∧ Nonempty (w.field_sieve_data sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.field_sieve_data sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.field_sieve_data sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    corner_distance_structure (lift_to_product_zmod θ q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
      (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction))
      (sieve_decay_level3 sc * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ h_siegel_exists h_theta_le_bound_2 hT hσ ζ h_cell_distance_bound_2 h_shifted_approx_struct h_seminorm_choice hζ h_zeta_pow h_range_base h_semi_norm h_seminorm_extension h_choose_3 h_seminorm_4 chosen_seminorm h_seminorm_witness h_seminorm_bound hq hQ
    pair_second_component left_kernel_of_one_minus_eps h_shift_le_out Q₂ _ hQ₂ h_q2_ne_q hypothesis_14
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : (0 : ℝ) ≤ sieve_decay_power sc 3 := Real.rpow_nonneg valuation_subring_integral _
  have key := product_sum_tower_bounds.product_convex_body_bound (w := w) θ (F := fun α => (ζ α).toapproximation_data_field_sieve_construction) (G := fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction)
    (H := fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction) (e := fun _ => sieve_decay_power sc 3) (fun _ => he0)
    (fun α _ _ h_subset_4 => product_sum_tower_bounds.distance_bound_under_tower h_siegel_exists h_theta_le_bound_2 hT (hQ α) (pair_second_component α) (hq α) (left_kernel_of_one_minus_eps α).1.some (left_kernel_of_one_minus_eps α).2.1.some
      (left_kernel_of_one_minus_eps α).2.2.some (h_shift_le_out α).1.some (h_shift_le_out α).2.1.some (h_shift_le_out α).2.2.some (hQ₂ α) (h_q2_ne_q α) (hypothesis_14 α).some
      (hζ α) (h_zeta_pow α) (h_range_base α) (h_semi_norm α) (chosen_seminorm α) (h_seminorm_witness α) (h_seminorm_bound α) h_subset_4)
  have hsq : √(∑ _α : σ, sieve_decay_power sc 3 ^ 2) = sieve_decay_level3 sc * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he0, sieve_decay_level3, mul_comm]
  rw [← hsq]
  exact key

theorem truncation_preserves_approximation_zmod_equidistribution_main {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : sieve_condition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (h_siegel_exists : (sc.T)⁻¹ ≤ θ) (hp : ∀ α m μ, p α m μ ≤ 1) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (tail_in_u : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (q' α) (fun m μ => p α m μ - θ), approximation_structure_zmod_equidistribution_main ζ)
    (h : lwe_rounding_error_bound sc p y lo U δ) :
    lwe_rounding_error_bound sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ) (lift_to_sum_zmod θ q' y) lo
      (U - 10 * Real.log sc.T) (δ + sieve_decay_power sc 4) := by
  exact sieve_coefficient_transfer.sieve_main_transfer hT hσ hU hθ h_siegel_exists hq tail_in_u y hex h

end spectral_character_approximation.zmod_equidistribution_main
