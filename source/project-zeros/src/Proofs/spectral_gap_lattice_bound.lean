module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.lwe_rounding_error
public import Proofs.shear_matrix_equidistribution
public import Proofs.free_lattice_independence
public import Proofs.approximation_transfer
public import Proofs.sieve_inner_product
public import Proofs.independence_norm_bounds
public import Proofs.norm_spectral_gap_bound
public import Proofs.sieved_vector_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.crt_combining_and_approximation_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.zmod_equidistribution_main

theorem spectral_gap_bound {sc : sieve_parameter_context} (hT : sieve_condition sc) {height_cardinality_instances : ℝ} (h_sc_reaches : 1 ≤ height_cardinality_instances) (h_le_t_6 : height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + 20 * sieve_decay_power sc 2 * height_cardinality_instances ≤ sieve_decay_level3 sc ^ 2 / 4 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have e2 : sieve_decay_power sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold sieve_decay_power; norm_num
  have matrix_divisibility_implies_subspace_preservation : sieve_decay_level3 sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold sieve_decay_level3 sieve_decay_power
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  set a : ℝ := -(1 / 9 : ℝ) + 1 / 1000 with ha
  have hinv : 1 / sc.T ≤ sc.T ^ a := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num [ha])
  have hmul : sieve_decay_power sc 2 * height_cardinality_instances ≤ sc.T ^ a := by
    rw [e2, ha, Real.rpow_add valuation_subring_integral]
    exact mul_le_mul_of_nonneg_left h_le_t_6 (by positivity)
  have h_valuation_sum_2 : (84 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    have h5 : (84 : ℝ) ^ (30 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (60 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 30)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((30 : ℕ) : ℝ) * (1 / 30) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 30 : ℝ) ≤ sc.T ^ (-(2 / 27 : ℝ) - a) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num [ha])
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) := by
    rw [← Real.rpow_add valuation_subring_integral]; ring_nf
  have last_component_8 : 0 ≤ sc.T ^ a := by positivity
  rw [matrix_divisibility_implies_subspace_preservation, hsplit]
  have hk := mul_le_mul_of_nonneg_left (h_valuation_sum_2.trans hb) last_component_8
  calc 1 / sc.T + 20 * sieve_decay_power sc 2 * height_cardinality_instances = 1 / sc.T + 20 * (sieve_decay_power sc 2 * height_cardinality_instances) := by ring
    _ ≤ sc.T ^ a + 20 * sc.T ^ a := add_le_add hinv (mul_le_mul_of_nonneg_left                  hmul (by norm_num))
    _ = sc.T ^ a * 84 / 4 := by ring
    _ ≤ sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) / 4 := div_le_div_of_nonneg_right                 hk (by norm_num)

end spectral_character_approximation.zmod_equidistribution_main.crt_combining_and_approximation_framework

namespace spectral_character_approximation.zmod_equidistribution_main

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_lattice_rounding_bound (hT : sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {height_cardinality_instances : ℝ} (h_sc_reaches : 1 ≤ height_cardinality_instances)
    (h_le_t_6 : height_cardinality_instances ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)] {p p' : σ → ℕ → ℝ → ℝ≥0} {lo U δ δ' S Λ e₀ : ℝ}
    (hgp : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) ≤ height_cardinality_instances ^ 2) (h_bound_p_prime : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α) ≤ height_cardinality_instances ^ 2)
    (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (tail_in_u : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (scaled_bound_2 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (h_bound_31 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T)
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)) ∧
        Nonempty (w.field_sieve_data sc (Q α) (p' α)))
    (v : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (boolean_component_weight : lwe_rounding_error_bound sc p v lo U δ)
    (v_none_eq_x : ∀ X : product_finite_type → ∀ α, ZMod (q α), uniform_random_variable X → norm_from_origin (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {h_cell_choice : ∀ α, structure_with_cell_distance_bound w sc (D α) (p' α)} (cell_choice : ∀ α, approximation_structure_zmod_equidistribution_main (h_cell_choice α))
    (hle : Le zmod_shift_add v (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_choice α).toapproximation_data_field_sieve_construction) (δ' * √(Fintype.card σ))) (infimum_related_value : valuation_ordering_property v S Λ e₀)
    {h_height_fn : ∀ α, structure_with_cell_distance_bound w sc (q' α) (p α)} (h_rank_bound_2 : ∀ α, approximation_structure_zmod_equidistribution_main (h_height_fn α)) :
    lwe_rounding_error_bound sc p (injective_reindex 1 q' v) lo (U - 10 * Real.log sc.T) (δ + sieve_decay_level3 sc) ∧
      ∀ X : product_finite_type → ∀ α, ZMod (q' α), uniform_random_variable X →
        dist ((injective_reindex 1 q' v).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_height_fn α).toapproximation_data_field_sieve_construction).Y X) ^ 2 ≤
          (√(∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α)) +
              ((δ' + sieve_decay_level3 sc) * √(Fintype.card σ) + e₀ +
                Λ * sqrt_three_tau_power_plus_tau_h (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) ^ 2 -
            ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) + 20 * (δ + sieve_decay_level3 sc) * Fintype.card σ * height_cardinality_instances := by
  classical
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have cumulative_implication : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ analytic_approx
  have approximation_bound_4 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h1 := scaled_bound_2 α
    have h2 := h_bound_31 α
    have h3 : (D α : ℝ) ≤ D α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) cumulative_implication
    linarith
  have not_bounded_algebraic_dep : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (p α)) := fun Q _ h1 h2 α => (hex Q h1 h2 α).1
  have hA1 : lwe_rounding_error_bound sc p (injective_reindex 1 q' v) lo (U - 10 * Real.log sc.T) (δ + sieve_decay_power sc 2) :=
    approximation_reduction_step hT hσ hU approximation_bound_4 tail_in_u v not_bounded_algebraic_dep boolean_component_weight
  have h_tail_sum_bound : sieve_decay_power sc 2 ≤ sieve_decay_level3 sc := by
    unfold sieve_decay_level3 sieve_decay_power
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hA2 : lwe_rounding_error_bound sc p (injective_reindex 1 q' v) lo (U - 10 * Real.log sc.T) (δ + sieve_decay_level3 sc) := by
    intro Q' _ h1 h2 J
    exact le_monotone_in_delta (hA1 Q' h1 h2 J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨hA2, fun X hX => ?_⟩
  have hn := crt_combining_and_approximation_framework.main_Y_bound hT hσ h_sc_reaches h_le_t_6 h_bound_p_prime scaled_bound_2 h_bound_31 v v_none_eq_x cell_choice hle infimum_related_value hX
  have h_j_bound_2 : ∀ X : product_finite_type → ∀ α, ZMod (q' α), uniform_random_variable X → norm_from_origin ((injective_reindex 1 q' v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) :=
    fun X hX => crt_combining_and_approximation_framework.bound_preserved_under_change v v_none_eq_x hX
  have h_q_le_q_4 : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have h1 := approximation_bound_4 α
    have h2 := hQ α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) cumulative_implication
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    nlinarith
  have pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    have := (hQl α).2
    linarith
  have log_q_bounds : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have is_isomorphism_data : ∀ α, w.field_sieve_data sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ log_q_bounds α).1
  have hip := lower_bound_inner_product hT hσ h_sc_reaches h_le_t_6 hgp hgp (injective_reindex 1 q' v) hA1 h_j_bound_2 h_q_le_q_4 hQl pair_second_component is_isomorphism_data is_isomorphism_data h_rank_bound_2 hX
  have hXs := (indep_pi_iff (E := fun α o => X o α)).1 hX
  have mZ : ∀ α, (h_height_fn α).Y (fun o => X o α) ∈ zero_valued_set w.A (fun o => X o α) :=
    fun α => ⟨(h_height_fn α).toapproximation_data_field_sieve_construction.fix _ (hXs.1 α), (h_height_fn α).toapproximation_data_field_sieve_construction.mean _ (hXs.1 α)⟩
  have hZ2 : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_height_fn α).toapproximation_data_field_sieve_construction).Y X) ^ 2 = ∑ α, norm_from_origin ((h_height_fn α).Y fun o => X o α) ^ 2 := by
    rw [← norm_sq_eq_sq_norm]
    simp only [← norm_sq_eq_sq_norm]
    exact independence_norm_misc.prod_sum_2 hXs.2 mZ mZ
  have proper_analytic : ∀ α, norm_from_origin ((h_height_fn α).Y fun o => X o α) ^ 2 ≤ weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) + 1 / sc.T := fun α => by
    have h := (h_rank_bound_2 α).sq_norm_eq_integral_sq _ (hXs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  have one_point_weighted_sum_probabilistic_independence_bounds : norm_from_origin ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_height_fn α).toapproximation_data_field_sieve_construction).Y X) ^ 2 ≤
      ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p α) (p α) + Fintype.card σ * (1 / sc.T) := by
    rw [hZ2]
    refine (Finset.sum_le_sum fun α _ => proper_analytic α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_sum_log_bound_3 := crt_combining_and_approximation_framework.spectral_gap_bound hT h_sc_reaches h_le_t_6
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hsq : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt valuation_bound_submodule_2
  have h5 : Fintype.card σ * (1 / sc.T) + 20 * sieve_decay_power sc 2 * height_cardinality_instances * Fintype.card σ ≤
      sieve_decay_level3 sc ^ 2 / 4 * Fintype.card σ := by
    have := mul_le_mul_of_nonneg_right h_sum_log_bound_3 valuation_bound_submodule_2
    linarith
  have hd := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure ((injective_reindex 1 q' v).Y X) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_height_fn α).toapproximation_data_field_sieve_construction).Y X)
  have ha0 := norm_nonneg_normed_cone_structure_3 ((injective_reindex 1 q' v).Y X)
  set a := norm_from_origin ((injective_reindex 1 q' v).Y X) with ha
  set A' := √(∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (p' α) (p' α)) with hA'
  set d₀ := (δ' + sieve_decay_level3 sc / 2) * √(Fintype.card σ : ℝ) + e₀ +
    Λ * sqrt_three_tau_power_plus_tau_h (Fintype.card σ * (sc.T ^ 4)⁻¹) S with hd₀
  set s := sieve_decay_level3 sc / 2 * √(Fintype.card σ : ℝ) with hs
  have hc0 : 0 ≤ sieve_decay_level3 sc := by unfold sieve_decay_level3 sieve_decay_power; positivity
  have hs0 : 0 ≤ s := by positivity
  have h2 : a ^ 2 ≤ (A' + d₀) ^ 2 := pow_le_pow_left₀ ha0 hn 2
  have normalized_cross_term : 0 ≤ A' + d₀ := ha0.trans hn
  have reduction_coordinate_height_dichotomy : (A' + d₀) ^ 2 + s ^ 2 ≤ (A' + (d₀ + s)) ^ 2 := by nlinarith [mul_nonneg normalized_cross_term hs0]
  have h7 : s ^ 2 = sieve_decay_level3 sc ^ 2 / 4 * Fintype.card σ := by rw [hs, mul_pow, hsq]; ring
  have z_sub_x_ne_zero : (δ' + sieve_decay_level3 sc) * √(Fintype.card σ : ℝ) + e₀ + Λ * sqrt_three_tau_power_plus_tau_h (Fintype.card σ * (sc.T ^ 4)⁻¹) S =
      d₀ + s := by rw [hd₀, hs]; ring
  rw [z_sub_x_ne_zero]
  rw [hd]
  linarith [h2, one_point_weighted_sum_probabilistic_independence_bounds, hip, h5, reduction_coordinate_height_dichotomy, h7]

end spectral_character_approximation.zmod_equidistribution_main
