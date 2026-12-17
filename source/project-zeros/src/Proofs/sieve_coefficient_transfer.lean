module

public import Proofs.lwe_rounding_error
public import Proofs.shear_matrix_equidistribution
import Proofs.free_lattice_independence
import Proofs.sieve_zeta_extension
import Proofs.tower_sieve_bounds
import Proofs.crt_convex_body_product
import Proofs.fiber_cardinality_crt_product
import Proofs.box_transfer_injectivity
import Proofs.zmod_sieve_equidistribution_2
import Proofs.modulus_refinement_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.sieve_coefficient_transfer

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem sieve_coefficient_inequality_sieve_coefficient_transfer (hT : sieve_condition sc) : 4 * sieve_decay_power sc 1 + 2 * sieve_decay_power sc 3 ≤ sieve_decay_power sc 4 := by
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_t_pos_2 : 0 < sc.T := lt_of_lt_of_le (by positivity) valuation_subring_integral
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  set u : ℝ := sc.T ^ (1 / 81 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow analytic_approx (by norm_num)
  have house_pow_le_pow_house : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 81) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_t_pos_2.le]
    congr 1
    ring
  have e1 : sieve_decay_power sc 1 = (u ^ 27)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold sieve_decay_power
    norm_num
  have eval_rename_sum_inr_eq_aeval_map : sieve_decay_power sc 3 = (u ^ 3)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold sieve_decay_power
    norm_num
  have bounded_rational_projection_from_linear_map : sieve_decay_power sc 4 = (u ^ 1)⁻¹ := by
    rw [← house_pow_le_pow_house, ← Real.rpow_neg h_t_pos_2.le]
    unfold sieve_decay_power
    norm_num
  have h_mem_filter : sc.T = u ^ 81 := by
    rw [← house_pow_le_pow_house]
    norm_num
  have hu3 : 3 ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 81 ≤ 3 ^ 81 := pow_le_pow_left₀ (by linarith) hlt.le 81
    have h3 : (3 : ℝ) ^ 81 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_indep_family_2 : sc.T < sc.T :=
      calc sc.T = u ^ 81 := h_mem_filter
        _ ≤ 3 ^ 81 := h1
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := valuation_subring_integral
    exact lt_irrefl _ h_indep_family_2
  rw [e1, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, ← inv_pow, ← inv_pow, ← inv_pow]
  set v : ℝ := u⁻¹ with boolean_component_weight
  have cons_le_sum_pairs : 0 ≤ v := by positivity
  have h_projection_2 : v ≤ 1 / 3 := by
    rw [boolean_component_weight]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hv1 : v ≤ 1 := by linarith
  have h_exp_lower_bound_2 : v ^ 27 ≤ v ^ 3 := pow_le_pow_of_le_one cons_le_sum_pairs hv1 (by norm_num)
  have global_presentation_existence_conjecture_trivial : v ^ 2 ≤ 1 / 9 := by nlinarith
  have v_cubed_le_v_div9 : v ^ 3 ≤ v / 9 := by
    have := mul_le_mul_of_nonneg_right global_presentation_existence_conjecture_trivial cons_le_sum_pairs
    rw [pow_succ]
    linarith
  rw [pow_one]
  linarith

theorem sieve_delta_bound (hT : sieve_condition sc) {δ : ℝ}
    (h0 : 0 ≤ (δ + (sieve_decay_power sc 1 + 2 * sieve_decay_power sc 3)) / √2 + 2 * sieve_decay_power sc 1) :
    (δ + (sieve_decay_power sc 1 + 2 * sieve_decay_power sc 3)) / √2 + 2 * sieve_decay_power sc 1 ≤ δ + sieve_decay_power sc 4 := by
  have hk := sieve_coefficient_inequality_sieve_coefficient_transfer hT
  have pfaffian_as_determinant_of_submatrix : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs1 : 1 ≤ √2 := by nlinarith
  have wr_first : √2 ≤ 3 / 2 := by nlinarith
  set x : ℝ := δ + (sieve_decay_power sc 1 + 2 * sieve_decay_power sc 3) with hx
  set z : ℝ := x / √2 with hz
  have hxz : x = z * √2 := by rw [hz]; field_simp
  have h_eval_vanishes : -(2 * sieve_decay_power sc 1) ≤ z := by linarith
  have hm : -(2 * sieve_decay_power sc 1) * (√2 - 1) ≤ z * (√2 - 1) := mul_le_mul_of_nonneg_right h_eval_vanishes (by linarith)
  have he1 : 0 ≤ sieve_decay_power sc 1 := by
    unfold sieve_decay_power
    exact Real.rpow_nonneg (le_trans (by positivity) hT.1) _
  have hm' : -(sieve_decay_power sc 1) ≤ -(2 * sieve_decay_power sc 1) * (√2 - 1) := by nlinarith
  have hδ : δ = z * √2 - (sieve_decay_power sc 1 + 2 * sieve_decay_power sc 3) := by linarith
  rw [hδ]
  nlinarith

instance nezero_sum_elim_product_sum_tower_bounds {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem sieve_main_transfer {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : sieve_condition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (h_siegel_exists : (sc.T)⁻¹ ≤ θ) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (tail_in_u : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.field_sieve_data sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (h : lwe_rounding_error_bound sc p y lo U δ) :
    lwe_rounding_error_bound sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ)
      (preimage_2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (probabilistic_independence_bounds.equiv_is_valid _)
        (scale_tower θ (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y))))) lo
      (U - 10 * Real.log sc.T) (δ + sieve_decay_power sc 4) := by
  intro saturation_connectedness_transfer _ h_matrix_eq_3 h_equivariance_2 J
  classical
  have valuation_subring_integral : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) valuation_subring_integral
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have t_pow_four_le_ten : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h_ratio_bound_6 : 0 ≤ sieve_decay_power sc 3 := Real.rpow_nonneg (le_trans (by positivity) valuation_subring_integral) _
  obtain ⟨K, hK0, opaque_proposition_trivial_proof, h_log_bound_156⟩ := modulus_refinement_bounds.natural_number_log_bound hT
  obtain ⟨Q₀, Q', h_aeval_ne_zero_5, h_q_prime_pos_2, hM⟩ := modulus_refinement_bounds.refined_modulus_construction hT hq tail_in_u saturation_connectedness_transfer h_matrix_eq_3 h_equivariance_2
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨(h_aeval_ne_zero_5 α).ne'⟩
  haveI : ∀ α, NeZero (Q' α) := fun α => ⟨(h_q_prime_pos_2 α).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K) := fun α => ⟨(Nat.mul_pos (h_aeval_ne_zero_5 α) hK0).ne'⟩
  haveI : ∀ α, NeZero (Q₀ α * K * K) := fun α => ⟨(Nat.mul_pos (Nat.mul_pos (h_aeval_ne_zero_5 α) hK0) hK0).ne'⟩
  have hlm : ∀ a b : ℕ, 0 < a → 0 < b → Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b :=
    fun a b ha hb => by
      push_cast
      exact Real.log_mul (Nat.cast_pos.mpr ha).ne' (Nat.cast_pos.mpr hb).ne'
  have hK1 : (1 : ℝ) ≤ K := le_trans t_plus_s1_ne opaque_proposition_trivial_proof
  have h_main_goal : 0 ≤ Real.log K := Real.log_nonneg hK1
  have h_log_bound : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.1.trans hUT
  have h_det_is_unit : ∀ α, Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hM α).2.2.2.2.2.1.trans hUT
  have hlc : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K := fun α => hlm _ _ (h_aeval_ne_zero_5 α) hK0
  have h_log_expand : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) = Real.log (Q₀ α) + Real.log K + Real.log K := fun α => by
    rw [hlm _ _ (Nat.mul_pos (h_aeval_ne_zero_5 α) hK0) hK0, hlc]
  have h_log_bound_84 : ∀ α, Real.log ((Q₀ α * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [hlc]
    linarith [(hM α).2.2.1]
  have h_q2_ne_q : ∀ α, Real.log ((Q₀ α * K * K : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    rw [h_log_expand]
    linarith [(hM α).2.2.1]
  have h_q0_times_t_bound : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left opaque_proposition_trivial_proof (Nat.cast_nonneg _)
  have q_k_t_pow_bound : ∀ α, ((Q₀ α * K : ℕ) : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α => by
    push_cast
    exact mul_le_mul_of_nonneg_left opaque_proposition_trivial_proof (by positivity)
  have scaled_t_pow_bound : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K : ℕ) : ℝ) := fun α =>
    (hM α).1.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) (h_q0_times_t_bound α))
  have h_qt_pow_le_q : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ((Q₀ α * K * K : ℕ) : ℝ) := fun α =>
    (scaled_t_pow_bound α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne) (q_k_t_pow_bound α))
  have h_hex_bound := hex Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, by linarith [(hM α).2.2.1]⟩)
  have h_hex := hex Q' (fun α => (hM α).2.2.2.1) (fun α => ⟨(hM α).2.2.2.2.1, by linarith [(hM α).2.2.2.2.2.1]⟩)
  have hex_applied := hex (fun α => Q₀ α * K) scaled_t_pow_bound (fun α => ⟨by rw [hlc]; linarith [(hM α).2.1],
    by rw [hlc]; linarith [(hM α).2.2.1]⟩)
  have hex_apply := hex (fun α => Q₀ α * K * K) h_qt_pow_le_q (fun α => ⟨by rw [h_log_expand]; linarith [(hM α).2.1],
    by rw [h_log_expand]; linarith [(hM α).2.2.1]⟩)
  choose ζ h_exp_arg_eq_zeta hζ using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (h_hex_bound α).1.some
  choose h_cell_distance_bound_2 h_zeta_properties h_zeta_pow using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (h_hex_bound α).2.1.some
  choose h_shifted_approx_struct h_zeta_4 h_range_base using fun α => exists_zeta_with_given_properties hT (h_det_is_unit α) (h_hex α).2.2.1.some
  choose h_seminorm_choice _ h_semi_norm using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (h_hex_bound α).2.2.1.some
  choose h_seminorm_extension _ chosen_seminorm using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (h_hex_bound α).2.2.2.1.some
  choose h_choose_3 _ h_seminorm_witness using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (h_hex_bound α).2.2.2.2.1.some
  choose h_seminorm_4 _ h_seminorm_bound using fun α => exists_zeta_with_given_properties hT (h_log_bound α) (h_hex_bound α).2.2.2.2.2.some
  have h1 := h Q₀ (fun α => (hM α).1) (fun α => ⟨(hM α).2.1, (hM α).2.2.1⟩) fun α => (h_hex_bound α).1.some
  have h_q_le_q_4 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α := fun α =>
    (hq α).trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) t_plus_s1_ne).trans (hM α).2.2.2.1)
  have h2 := product_sum_tower_bounds.le_product_bound_product_sum_tower_bounds hT hσ h_log_bound hq h_q_le_q_4 θ (fun α => (h_hex_bound α).1.some) y h1
  have h3 : corner_distance_structure (scale_tower θ (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd
      (product_structure_q_qprime θ Q' (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)))))
      (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction)) (√(∑ _α : σ, sieve_decay_power sc 3 ^ 2)) :=
    product_sum_tower_bounds.product_convex_body_bound θ (e := fun _ => sieve_decay_power sc 3) (fun _ => h_ratio_bound_6) fun α Z X' h_subset_4 =>
      product_sum_tower_bounds.distance_bound_under_tower h_siegel_exists hθ hT (h_q0_times_t_bound α) (h_log_bound_84 α) (hM α).2.2.2.2.2.2.1 (hex_applied α).1.some
        (hex_applied α).2.1.some (hex_applied α).2.2.1.some (hex_applied α).2.2.2.1.some (hex_applied α).2.2.2.2.1.some
        (hex_applied α).2.2.2.2.2.some (q_k_t_pow_bound α) (h_q2_ne_q α) (hex_apply α).2.1.some (hζ α) (h_zeta_pow α) (h_range_base α) (h_semi_norm α)
        (chosen_seminorm α) (h_seminorm_witness α) (h_seminorm_bound α) h_subset_4
  simp only [h_exp_arg_eq_zeta, h_zeta_properties, h_zeta_4] at h3
  have h4 := le_approximate_triangle h2 h3
  let valuation_order_structure : ∀ s : σ ⊕ σ, w.field_sieve_data sc (Sum.elim Q₀ Q' s)
      (Sum.elim (fun α m μ => min (p α m μ) θ) (fun α m μ => p α m μ - θ) s) := fun s =>
    match s with
    | .inl α => (h_hex_bound α).2.1.some
    | .inr α => (h_hex α).2.2.1.some
  have h5 := product_sum_tower_bounds.box_le_transfer (Q := Sum.elim Q₀ Q') (fun s => (valuation_order_structure s).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
    (scale_tower θ (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' y)))) h4
  have hsum : √(∑ _α : σ, sieve_decay_power sc 3 ^ 2) = sieve_decay_power sc 3 * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq h_ratio_bound_6, mul_comm]
  have hcard : (Fintype.card (σ ⊕ σ) : ℝ) = 2 * Fintype.card σ := by
    rw [Fintype.card_sum]
    push_cast
    ring
  set delta_def : ℝ := (δ + (sieve_decay_power sc 1 + 2 * sieve_decay_power sc 3)) / √2 with h_scaled_sum_2
  have hB : δ * √(Fintype.card σ) + sieve_decay_power sc 1 * √(Fintype.card σ) + 2 * √(∑ _α : σ, sieve_decay_power sc 3 ^ 2) =
      delta_def * √(Fintype.card (σ ⊕ σ)) := by
    rw [hsum, hcard, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), h_scaled_sum_2]
    have : √2 ≠ 0 := by positivity
    field_simp
    ring
  have reduction_coordinate_height_dichotomy := le_monotone_in_delta h5 (le_of_eq hB)
  have hσ2 : (Fintype.card (σ ⊕ σ) : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have log_sum_elim_le_t_pow : ∀ s, Real.log ((Sum.elim Q₀ Q' s : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun s => by
    cases s with
    | inl α => exact h_log_bound α
    | inr α => exact h_det_is_unit α
  have h_equivariance_bound : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 4 ≤ saturation_connectedness_transfer s := fun s =>
    (mul_le_mul_of_nonneg_left t_pow_four_le_ten (Nat.cast_nonneg _)).trans (h_matrix_eq_3 s)
  have h_scaled_bound_10 : ∀ s, (saturation_connectedness_transfer s : ℝ) * sc.T ^ 4 ≤ ((Sum.elim Q₀ Q' s : ℕ) : ℝ) := fun s => by
    cases s with
    | inl α => exact (hM α).2.2.2.2.2.2.2.1
    | inr α => exact (hM α).2.2.2.2.2.2.2.2
  have h7 := fiber_sieve_associativity_bounds.sieve_majorant_transfer hT hσ2 _ log_sum_elim_le_t_pow valuation_order_structure reduction_coordinate_height_dichotomy h_equivariance_bound h_scaled_bound_10 J
  refine ⟨h7.1, fun A X h_mul_le_16 => ?_⟩
  have d := h7.2 A X h_mul_le_16
  have d0 := dist_nonneg.trans d
  rcases (Real.sqrt_nonneg (Fintype.card (σ ⊕ σ) : ℝ)).eq_or_lt with hz | hpos
  · rw [← hz, mul_zero] at d ⊢
    exact d
  · have hnn : 0 ≤ delta_def + 2 * sieve_decay_power sc 1 := (mul_nonneg_iff_of_pos_right hpos).mp d0
    exact d.trans (mul_le_mul_of_nonneg_right (sieve_delta_bound hT hnn) hpos.le)

end spectral_character_approximation.zmod_equidistribution_main.sieve_coefficient_transfer
