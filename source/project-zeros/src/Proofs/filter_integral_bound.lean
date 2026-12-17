module
public import Proofs.cone_weight_admissible_seminorm
public import Proofs.cone_evaluation_sieve

public import Proofs.reduced_polynomial_triple
public import Proofs.convolution_split_bounds
public import Proofs.step_convolution_pairing
public import Proofs.cone_sequence_identities
public import Proofs.integral_symmetric_inequality
public import Proofs.triangle_wave_floor_parity
public import Proofs.cone_weight_admissible_seminorm
public import Proofs.cone_evaluation_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}

open Polynomial in
private theorem filter_bound_with_polynomial_data (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    {ε : ℝ} (hε : 0 < ε) {tag_of : ℝ≥0} (h_pos_zero_two : 1 ≤ tag_of)
    {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * tag_of) (tag_of : ℝ) ⊆ 𝒥) (complex_structure_sq : 𝒥 ⊆ open_interval_one_to_p p)
    {U : Set ℝ} (hU : MeasurableSet U) (h_mem_set_2 : U ⊆ Set.Ioc (ε * tag_of) (tag_of : ℝ))
    {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / tag_of) = e ∧ 0 < residual_half_max (μ / tag_of))
    {f g : (ZMod p)[X]} {e' : Fin 3 → ℕ} {t : option_int_type} (h_log_height_bound : cone_sequence_polynomial_identities.coprime_valuation_condition_cone_sequence_polynomial_identities p f g e' t)
    (coroot_commutes_with_other_e : ∀ v, (e' v : ℤ) ≤ e v) (hsum : ∑ v, e v + 2 * ((max_nat_degree f g : ℕ) : ℤ) + 1 ≤ 2 * ∑ v, (e' v : ℤ)) :
    tag_of * r * κ * cone_self_pairing_sum p n (decreasing_weight_vector r U) + κ * (triangular_number_shifted r : ℝ) * tag_of * ∫ μ in U, residual_half_max (μ / tag_of) / μ ≤
      inner_product_form (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => span_of_finset_pairwise Finset.univ fun k : Fin κ =>
                          cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) • decreasing_scalar_cone_sequence r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                            (fun ω => Z ω k) (Q_to_B (three_point_index p x))) (option_int_type.mk_word p (some 0)))
        (cone_product_def S n (decreasing_weight_vector r U) Z t) := by
  have h_valuation_ring_prop : (0 : ℝ) < tag_of := by
    have : (1 : ℝ) ≤ tag_of := by exact_mod_cast h_pos_zero_two
    linarith
  have h_subset_support : U ⊆ open_interval_one_to_p p := fun μ hμ => complex_structure_sq (hsub (h_mem_set_2 hμ))
  have hT := fun v : Fin 3 => cone_sequence_polynomial_identities.indicator_properties_cone_sequence_polynomial_identities (p := p) hrn jacket_instance (tag_of * (complement_weight v).toNNReal) (e' v)
  have h_separation_2 : (fun x => span_of_finset_pairwise Finset.univ fun k : Fin κ =>
      cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) • decreasing_scalar_cone_sequence r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
        (fun ω => Z ω k) (Q_to_B (three_point_index p x))) =
      fun x => cone_product_def S n (decreasing_scalar_cone_sequence r r (cone_sequence_polynomial_identities.indicator_min_truncation (tag_of * (complement_weight (three_point_index p x)).toNNReal) (e' (three_point_index p x)) 𝒥) +
        decreasing_scalar_cone_sequence r r (cone_sequence_polynomial_identities.indicator_complement_truncation (tag_of * (complement_weight (three_point_index p x)).toNNReal) (e' (three_point_index p x)) 𝒥)) Z (Q_to_B (three_point_index p x)) := by
    funext x
    rw [cone_product_def, (hT (three_point_index p x)).2.2.2.2.2.2.1]
  rw [h_separation_2]
  obtain ⟨-, -, main_theorem_assembly_3, top_val_eq, hσ, h_cov_result⟩ := cone_sequence_polynomial_identities.measure_integral_identities_for_prime_power (n := n) hW hrn hU h_subset_support (hT 0).2.2.2.2.2.2.2.1
  have hB := cone_sequence_polynomial_identities.main_inequality_bound_cone_sequence_polynomial_identities S hW hp hn one_point_weighted_sum_probabilistic_independence_bounds h_log_height_bound hσ h_cov_result
    (fun v => decreasing_scalar_cone_sequence r r (cone_sequence_polynomial_identities.indicator_min_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥))
    (fun v => decreasing_scalar_cone_sequence r r (cone_sequence_polynomial_identities.indicator_complement_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥))
    (fun v => (hT v).1) (fun v => (hT v).2.1) (fun v => (hT v).2.2.1) (fun v => (hT v).2.2.2.1)
    (fun v => (hT v).2.2.2.2.1) (fun v h => (hT v).2.2.2.2.2.1 h)
  refine le_trans ?_ hB
  have hg : ∀ v, cone_pairing_sum p n (decreasing_scalar_cone_sequence r r (cone_sequence_polynomial_identities.indicator_min_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥)) (decreasing_weight_vector r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + triangular_number_shifted r) / 2 *
        ∫ μ in U, (cone_sequence_polynomial_identities.indicator_min_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (cone_sequence_polynomial_identities.measure_integral_identities_for_prime_power (n := n) hW hrn hU h_subset_support (hT v).2.2.2.2.2.2.2.1).1
  have hG : ∀ v, cone_pairing_sum_reversed p n (decreasing_scalar_cone_sequence r r (cone_sequence_polynomial_identities.indicator_complement_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥)) (decreasing_weight_vector r U) =
      ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - triangular_number_shifted r) / 2 *
        ∫ μ in U, (cone_sequence_polynomial_identities.indicator_complement_truncation (tag_of * (complement_weight v).toNNReal) (e' v) 𝒥 μ : ℝ) / μ :=
    fun v => (cone_sequence_polynomial_identities.measure_integral_identities_for_prime_power (n := n) hW hrn hU h_subset_support (hT v).2.2.2.2.2.2.2.2).2.1
  have h_step_bound := cone_sequence_polynomial_identities.normalized_gap_bounds (tag_of := tag_of) (by exact_mod_cast h_valuation_ring_prop) (b := ε * tag_of) (mul_pos hε h_valuation_ring_prop) hU h_mem_set_2
    (fun μ hμ => hsub (h_mem_set_2 hμ)) he coroot_commutes_with_other_e hsum ((r : ℝ) * ((r : ℝ) * (r + 1) / 2)) (triangular_number_shifted r) (Nat.cast_nonneg _)
  have hk := mul_le_mul_of_nonneg_left h_step_bound (Nat.cast_nonneg (α := ℝ) κ)
  simp only [hg, hG, main_theorem_assembly_3, top_val_eq]
  convert hk using 1 <;> ring

theorem filter_bound_half_interval (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_p_large : 20 / ε < p) {tag_of : ℝ≥0} (h_pos_zero_two : 1 ≤ tag_of)
    {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * tag_of) (tag_of : ℝ) ⊆ 𝒥) (complex_structure_sq : 𝒥 ⊆ open_interval_one_to_p p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (h_mem_set_2 : U ⊆ Set.Ioc ((tag_of : ℝ) / 2) tag_of) (hD : ∀ μ ∈ U, 0 < residual_half_max (μ / tag_of)) :
    tag_of * r * κ * cone_self_pairing_sum p n (decreasing_weight_vector r U) + κ * (triangular_number_shifted r : ℝ) * tag_of * ∫ μ in U, residual_half_max (μ / tag_of) / μ ≤
      inner_product_form (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => span_of_finset_pairwise Finset.univ fun k : Fin κ =>
                          cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) • decreasing_scalar_cone_sequence r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                            (fun ω => Z ω k) (Q_to_B (three_point_index p x))) (option_int_type.mk_word p (some 0)))
        (cone_product_def S n (decreasing_weight_vector r U) Z (some 0)) := by
  have h_valuation_ring_prop : (0 : ℝ) < tag_of := by
    have : (1 : ℝ) ≤ tag_of := by exact_mod_cast h_pos_zero_two
    linarith
  obtain ⟨h_log_height_bound, total_coeff_degree⟩ := cone_sequence_polynomial_identities.base_case_polynomial_identity hp
  have u_subset_ioc : U ⊆ Set.Ioc (ε * tag_of) (tag_of : ℝ) := fun μ hμ =>
    ⟨lt_of_le_of_lt (by nlinarith) (h_mem_set_2 hμ).1, (h_mem_set_2 hμ).2⟩
  refine filter_bound_with_polynomial_data S hW hp hn hrn one_point_weighted_sum_probabilistic_independence_bounds hε h_pos_zero_two jacket_instance hsub complex_structure_sq hU u_subset_ioc (e := fun _ => 1) (fun μ hμ => ⟨?_, hD μ hμ⟩)
    h_log_height_bound (fun _ => le_rfl) ?_
  · funext v
    apply ev_equals_one_for_large_x
    have h1 := (h_mem_set_2 hμ).1
    rw [lt_div_iff₀ h_valuation_ring_prop]
    linarith
  · rw [total_coeff_degree]
    simp

theorem filter_bound_existential_t (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_p_large : 20 / ε < p) {tag_of : ℝ≥0} (h_pos_zero_two : 1 ≤ tag_of)
    {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * tag_of) (tag_of : ℝ) ⊆ 𝒥) (complex_structure_sq : 𝒥 ⊆ open_interval_one_to_p p)
    {U : Set ℝ} (hU : MeasurableSet U)
    (h_mem_set_2 : U ⊆ Set.Ioc (ε * tag_of) (2 / 5 * tag_of)) {e : Fin 3 → ℤ} (he : ∀ μ ∈ U, ev (μ / tag_of) = e)
    (hD : ∀ μ ∈ U, 0 < residual_half_max (μ / tag_of)) :
    ∃ t : option_int_type, tag_of * r * κ * cone_self_pairing_sum p n (decreasing_weight_vector r U) + κ * (triangular_number_shifted r : ℝ) * tag_of * ∫ μ in U, residual_half_max (μ / tag_of) / μ ≤
      inner_product_form (fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => span_of_finset_pairwise Finset.univ fun k : Fin κ =>
                          cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) • decreasing_scalar_cone_sequence r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
                            (fun ω => Z ω k) (Q_to_B (three_point_index p x))) (option_int_type.mk_word p (some 0)))
        (cone_product_def S n (decreasing_weight_vector r U) Z t) := by
  have h_valuation_ring_prop : (0 : ℝ) < tag_of := by
    have : (1 : ℝ) ≤ tag_of := by exact_mod_cast h_pos_zero_two
    linarith
  have u_subset_ioc : U ⊆ Set.Ioc (ε * tag_of) (tag_of : ℝ) := fun μ hμ =>
    ⟨(h_mem_set_2 hμ).1, le_trans (h_mem_set_2 hμ).2 (by nlinarith)⟩
  rcases Set.eq_empty_or_nonempty U with h_bound_56 | ⟨μ₀, hμ₀⟩
  · obtain ⟨h_log_height_bound, total_coeff_degree⟩ := cone_sequence_polynomial_identities.base_case_polynomial_identity hp
    refine ⟨some 0, filter_bound_with_polynomial_data S hW hp hn hrn one_point_weighted_sum_probabilistic_independence_bounds hε h_pos_zero_two jacket_instance hsub complex_structure_sq hU u_subset_ioc (e := fun _ => 1)
      (fun μ hμ => by rw [h_bound_56] at hμ; exact absurd hμ (Set.notMem_empty μ)) h_log_height_bound (fun _ => le_rfl) ?_⟩
    rw [total_coeff_degree]
    simp
  have hx : 0 < μ₀ / tag_of := div_pos (lt_trans (mul_pos hε h_valuation_ring_prop) (h_mem_set_2 hμ₀).1) h_valuation_ring_prop
  have hex : ev (μ₀ / tag_of) = e := he μ₀ hμ₀
  have hA : ∀ v, 0 ≤ A v := fun v => by fin_cases v <;> norm_num [A]
  have hfl : ∀ v, 0 ≤ ⌊A v / (μ₀ / tag_of)⌋ := fun v => Int.floor_nonneg.2 (div_nonneg (hA v) hx.le)
  have he1 : ∀ v, 1 ≤ e v := by
    intro v
    rw [← hex]
    unfold ev
    have := Finset.sum_nonneg (s := Finset.univ.erase v) (fun v' _ => hfl v')
    linarith
  have heN : ∀ v, (((e v).toNat : ℕ) : ℤ) = e v := fun v => Int.toNat_of_nonneg (by linarith [he1 v])
  have hF0 : 0 ≤ ∑ v, ⌊A v / (μ₀ / tag_of)⌋ := Finset.sum_nonneg fun v _ => hfl v
  have hd : (((∑ v, ⌊A v / (μ₀ / tag_of)⌋ + 1).toNat : ℕ) : ℤ) = ∑ v, ⌊A v / (μ₀ / tag_of)⌋ + 1 :=
    Int.toNat_of_nonneg (by linarith)
  have h_sum_eq_zero_2 : ∑ v, e v = 2 * ∑ v, ⌊A v / (μ₀ / tag_of)⌋ + 3 := by rw [← hex]; exact sum_ev_equals_twice_floor_sum_plus_three _
  have h_summable_norm : ∑ v, (e v).toNat = 2 * (∑ v, ⌊A v / (μ₀ / tag_of)⌋ + 1).toNat + 1 := by
    have : ((∑ v, (e v).toNat : ℕ) : ℤ) = ((2 * (∑ v, ⌊A v / (μ₀ / tag_of)⌋ + 1).toNat + 1 : ℕ) : ℤ) := by
      push_cast
      rw [Finset.sum_congr rfl (fun v _ => heN v), h_sum_eq_zero_2, hd]
      ring
    exact_mod_cast this
  have h_lift_preserves_pair : ∀ v v', v ≠ v' → (∑ v, ⌊A v / (μ₀ / tag_of)⌋ + 1).toNat < (e v).toNat + (e v').toNat := by
    intro v v' h
    have h1 := ev_pairwise_lower_bound hx h
    rw [hex] at h1
    have : (((∑ v, ⌊A v / (μ₀ / tag_of)⌋ + 1).toNat : ℕ) : ℤ) < (((e v).toNat + (e v').toNat : ℕ) : ℤ) := by
      push_cast
      rw [heN, heN, hd]
      exact h1
    exact_mod_cast this
  obtain ⟨f, g, e', t, h_log_height_bound, hle, hsum'⟩ := cone_sequence_polynomial_identities.existence_of_reduced_polynomial_triple hp (fun v => (e v).toNat) _ h_summable_norm h_lift_preserves_pair
  refine ⟨t, filter_bound_with_polynomial_data S hW hp hn hrn one_point_weighted_sum_probabilistic_independence_bounds hε h_pos_zero_two jacket_instance hsub complex_structure_sq hU u_subset_ioc (e := e)
    (fun μ hμ => ⟨he μ hμ, hD μ hμ⟩) h_log_height_bound (fun v => ?_) ?_⟩
  · rw [← heN v]
    exact_mod_cast hle v
  · have h2 : ((∑ v, (e v).toNat + 2 * max_nat_degree f g + 1 : ℕ) : ℤ) ≤ ((2 * ∑ v, e' v : ℕ) : ℤ) := by
      exact_mod_cast hsum'
    push_cast at h2
    rw [Finset.sum_congr rfl (fun v _ => heN v)] at h2
    exact h2

end spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds
