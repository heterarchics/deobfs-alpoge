module
public import Proofs.crt_convolution_identity
public import Proofs.field_sieve_parametric_estimate
public import Proofs.scaled_distance_bounds
public import Proofs.pi_finset_cardinality

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.mean_rms_galois_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

theorem mean_le_rms_inequality_mean_rms_galois_bound {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i) / Fintype.card ι ≤ Real.sqrt ((∑ i, f i ^ 2) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ (∑ i, f i) / Fintype.card ι := div_nonneg (Finset.sum_nonneg fun i _ => hf i) hN.le
  apply Real.le_sqrt_of_sq_le
  have hcs : (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    simpa using this
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  nlinarith [hcs]

open Classical in
theorem galois_module_distribution_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ}
    {ζ : ℝ} (T : w.bounded_ideal_data ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes}
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.tendsto_to_zero_transverse_tendsto ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {S t e : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {E : Fin 2 → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable (shifted_pair (E 0) (E 1)))
    {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {ε₁ δ' δ η h_complexity_nn ζ' : ℝ}
    (F : span_relation_cone_pairing_decomposition.main_hypothesis_structure_distance_bound_and_measure_construction (w.sys P h7) n (E 0) (T.scaled_lift_zmod P n (E 1)) t ((k : ℝ) * t) e S k i₀ om (w.bounded_finset_field_sieve_construction Y N') G
      (T.def_complement_subset_mod_p β P n (w.floor_scaled_power_field_sieve_construction Y S) k) (w.pair_with_element_from_galois β (H' := w.floor_scaled_power_field_sieve_construction Y S)) (w.false_paired_element_from_galois β (H' := w.floor_scaled_power_field_sieve_construction Y S))
      (T.def_pair_with_shifted_element β P (H' := w.floor_scaled_power_field_sieve_construction Y S)) (T.coefficient_mod_p P n) (T.log2_T_plus_one β N') ε₁ δ' δ S η h_complexity_nn ζ' (1 / (w.floor_scaled_power_field_sieve_construction Y S : ℝ)))
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ w.floor_scaled_power_field_sieve_construction Y S)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (h_coeff_bound_2 : ∀ b : Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S)),
      NumberField.house ((T.slope_at_prime (w.pair_with_element_from_galois β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (chi_exists : ∀ b : Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S)), T.slope_at_prime (w.pair_with_element_from_galois β b) ≠ 0)
    (h_sqrt_bound_20 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.floor_scaled_power_field_sieve_construction Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (h_param_bound : (k : ℝ) * (k + 1) / w.floor_scaled_power_field_sieve_construction Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S))) × G =>
        ¬ (T.construct_lattice_instance_crt_twisted_module_construction β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists x).good_function_structure_probabilistic_independence_bounds P).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S))) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S))) × G,
        if (T.construct_lattice_instance_crt_twisted_module_construction β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists x).good_function_structure_probabilistic_independence_bounds P then
          dist ((T.construct_lattice_instance_crt_twisted_module_construction β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists x).sieve_vector_construction P
              (w.A.res P) (w.omega_is_good.cone_module_from_family P n ![om, om] E))
            (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t ((k : ℝ) * t)) e om, additive_combinatorics_sieve.error_bound_no_gamma e om] E)
        else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S))) × G) ≤ S⁻¹ ^ 8 := by
  classical
  set H' := w.floor_scaled_power_field_sieve_construction Y S with h_apply_3
  set formal_derivative_coefficientwise := T.construct_lattice_instance_crt_twisted_module_construction (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists with rep_zero_witness
  set height_transfer_under_map : (Fin k → (Bool × (w.D → Fin H')) × G) → Prop := fun x =>
    injective_classification_in_set (span_relation_cone_pairing_decomposition.character_evaluation_onepoint (P : ℕ) (T.coefficient_mod_p P n ∘ w.pair_with_element_from_galois β) G) (span_relation_cone_pairing_decomposition.complement_set_one_point (P : ℕ) (T.def_complement_subset_mod_p β P n H' k)) x
    with h_remaining_21
  have h_good_bounds_2 : ∀ x, height_transfer_under_map x → (formal_derivative_coefficientwise x).good_function_structure_probabilistic_independence_bounds P := fun x hx =>
    (T.lattice_readout_equivalence β hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists hIn hP hn F.lifts.off x).2
      (by rw [T.select_injective_index_identity_when_predicate_holds β hk hx]; exact hx)
  have h_log_cubed_eq_2 := span_relation_cone_pairing_decomposition.filter_avoidance_bound (G := G) (k := k) F.lifts.atom F.lifts.off
  have := F.lifts.theta_nonempty
  have h_claim_5 : (0 : ℝ) < Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := by
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have zero_character_bounded_denominator : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have integral_valued_implies_bounded_denominator : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right zero_character_bounded_denominator hS2
      _ ≤ S⁻¹ ^ 8 / 2 := h_param_bound
  have h_bound_ineq : ((Finset.univ.filter fun x => ¬ height_transfer_under_map x).card : ℝ) /
      Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤ (k : ℝ) * (k + 1) / H' := by
    refine h_log_cubed_eq_2.trans (le_of_eq ?_)
    rw [mul_one_div]
  have roots_finset_card_le : ((Finset.univ.filter fun x => ¬ (formal_derivative_coefficientwise x).good_function_structure_probabilistic_independence_bounds P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ height_transfer_under_map x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (h_good_bounds_2 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (formal_derivative_coefficientwise x).good_function_structure_probabilistic_independence_bounds P).card : ℝ) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)
        ≤ (Finset.univ.filter fun x => ¬ height_transfer_under_map x).card / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) :=
          div_le_div_of_nonneg_right roots_finset_card_le h_claim_5.le
      _ ≤ (k : ℝ) * (k + 1) / H' := h_bound_ineq
      _ ≤ S⁻¹ ^ 8 := by have : (0 : ℝ) ≤ S⁻¹ ^ 8 := by positivity
                        linarith
  · have hi₀ : i₀ ≤ n := by
      have h1 := F.hyps.h_threshold_8
      have h2 : (0 : ℝ) < 1 / (2 * e) := by have := F.hyps.chain_edge_lengths_positive; positivity
      exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
    have hom : decreasing_truncated_sequence_prop n om := additive_combinatorics_sieve.Cone.cone_monotonicity_and_distance_bounds.property_upward_closed F.hyps.iterative_join hi₀
    have hst := additive_combinatorics_sieve.sequence_construction_and_weighted_identities.for_composite_functions F.hyps
    set h_mollifier_conv := mollifier_function_construction (w.sys P h7) n (additive_combinatorics_sieve.measurable_bounded_integrals.composition_measurable_bounded_integrals t ((k : ℝ) * t) e om) (E 0) ⊞₂
      mollifier_function_construction (w.sys P h7) n (additive_combinatorics_sieve.measurable_bounded_integrals.base_error_term e om) (T.scaled_lift_zmod P n (E 1)) with h_proof
    have cone_module_eq : w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t ((k : ℝ) * t)) e om, additive_combinatorics_sieve.error_bound_no_gamma e om] E =
        (w.core P).core_morphism_map h_mollifier_conv := by
      rw [T.convolution_decomposition_crt_twisted_module_construction h7 hIn hP hn hst.1 hst.2 hE, h_proof, (w.core P).additive_probabilistic_independence_bounds]
      rfl
    set d : (Fin k → (Bool × (w.D → Fin H')) × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (weighted_sum_from_classification (P : ℕ) (span_relation_cone_pairing_decomposition.character_evaluation_onepoint (P : ℕ) (T.coefficient_mod_p P n ∘ w.pair_with_element_from_galois β) G)
          (span_relation_cone_pairing_decomposition.combined_measure_element (w.sys P h7) n om (E 0) (T.scaled_lift_zmod P n (E 1)) t e (w.bounded_finset_field_sieve_construction Y N') G (T.log2_T_plus_one β N' ∘ w.pair_with_element_from_galois β))
            y).support_pair ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 (P : ℕ)) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 (P : ℕ)))) h_mollifier_conv with hd
    have reduce_polynomial_identity_to_S : ∀ x, (formal_derivative_coefficientwise x).good_function_structure_probabilistic_independence_bounds P → dist ((formal_derivative_coefficientwise x).sieve_vector_construction P (w.A.res P) (w.omega_is_good.cone_module_from_family P n ![om, om] E))
        (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t ((k : ℝ) * t)) e om, additive_combinatorics_sieve.error_bound_no_gamma e om] E) =
          d (T.select_injective_index β hk x) := by
      intro x hx
      rw [rep_zero_witness, T.main_evaluation_identity_crt_twisted_module_construction β h7 hIn hP hn hom hE hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists x hx, cone_module_eq,
        (w.core P).core_map_is_isometry.dist_eq]
    have modular_diff_hyp : ∀ y, d y ≤ 20 * S ^ 2 := fun y => span_relation_cone_pairing_decomposition.dist_bound_20M_sq F y
    have moller_character_formula : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have s_pow_20_pos : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have log_height_bound : ∀ x, (if (formal_derivative_coefficientwise x).good_function_structure_probabilistic_independence_bounds P then dist ((formal_derivative_coefficientwise x).sieve_vector_construction P (w.A.res P) (w.omega_is_good.cone_module_from_family P n ![om, om] E))
        (w.omega_is_good.cone_module_from_family P n ![additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t ((k : ℝ) * t)) e om, additive_combinatorics_sieve.error_bound_no_gamma e om] E) else 0) ≤
        (if height_transfer_under_map x then d x else 0) + (if height_transfer_under_map x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (formal_derivative_coefficientwise x).good_function_structure_probabilistic_independence_bounds P <;> by_cases hx : height_transfer_under_map x
      · rw [if_pos hg, if_pos hx, if_pos hx, reduce_polynomial_identity_to_S x hg, T.select_injective_index_identity_when_predicate_holds β hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, reduce_polynomial_identity_to_S x hg, zero_add]; exact modular_diff_hyp _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact moller_character_formula x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact s_pow_20_pos
    have hsum := Finset.sum_le_sum fun x
      (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × (w.D → Fin H')) × G))) => log_height_bound x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × (w.D → Fin H')) × G, if height_transfer_under_map x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ height_transfer_under_map x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have construction_bound := span_relation_cone_pairing_decomposition.expected_squared_distance_bound F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at construction_bound
    have hj := mean_le_rms_inequality_mean_rms_galois_bound (fun x => if height_transfer_under_map x then d x else 0)
      (fun x => by by_cases hx : height_transfer_under_map x <;> simp only [hx, if_true, if_false] <;> [exact moller_character_formula x; exact le_rfl])
    have hsq : ∀ x, (if height_transfer_under_map x then d x else 0) ^ 2 = if height_transfer_under_map x then d x ^ 2 else 0 := fun x => by
      by_cases hx : height_transfer_under_map x <;> simp [hx]
    simp only [hsq] at hj
    have e1 : (10 : ℝ) ^ 6 * S ^ 4 * (δ + ζ' + 1 / (k : ℝ) + 1 / t + (k : ℝ) ^ 3 * (1 / (H' : ℝ))) =
        10 ^ 6 * S ^ 4 * (δ + ζ' + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H') := by ring
    have hA : (∑ x, if height_transfer_under_map x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) ≤
        S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans h_sqrt_bound_20)
      rw [← e1]
      exact construction_bound
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ height_transfer_under_map x).card : ℝ) /
        Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ height_transfer_under_map x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left h_bound_ineq s_pow_20_pos
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := h_param_bound
    calc _ ≤ ((∑ x, if height_transfer_under_map x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ height_transfer_under_map x).card) /
          Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) := div_le_div_of_nonneg_right hsum h_claim_5.le
      _ = (∑ x, if height_transfer_under_map x then d x else 0) / Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ height_transfer_under_map x).card : ℝ) /
            Fintype.card (Fin k → (Bool × (w.D → Fin H')) × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring

end additive_combinatorics_sieve.Field.field_galois_approximation.mean_rms_galois_bound
