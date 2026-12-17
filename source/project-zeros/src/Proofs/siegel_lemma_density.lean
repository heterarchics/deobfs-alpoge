module
public import Proofs.siegel_lemma_statement
public import Proofs.core_evaluation_identity
public import Proofs.entropy_error_term_bounds
public import Proofs.size_condition_construction
public import Proofs.squared_distance_bound
public import Proofs.sieve_pair_existence
import Proofs.finset_sum_pairing_identities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

theorem mean_le_rms_inequality_additive_combinatorics_sieve {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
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
theorem large_sieve_density_bound (w : main_construction_data_additive_combinatorics_sieve) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {S t e : ℝ} {k Y N' n i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} {convolution_arg_2 convolution_arg : product_finite_type → ZMod ((P : ℕ) ^ n)} {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {ε₁ δ' δ η ζ : ℝ}
    (F : sieve_hypotheses_structure (w.sys P h7) n convolution_arg_2 convolution_arg t ((k : ℝ) * t) e S k i₀ om (three_element_test_set Y N') G Y N'
      (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S) ε₁ δ' δ S η (δ ^ 2 / 4) ζ)
    (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_bound_le_y : parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S ≤ Y) (hk : k ≤ parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S) (ht : 0 < t)
    (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1) [NeZero (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S)]
    (evals_vanish : Y ≤ (P : ℕ)) (h_diag : (P : ℕ) ≤ Y + parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S) (h_reindex : 4 * parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S + k ≤ (P : ℕ))
    (h_sqrt_bound_20 : Real.sqrt (10 ^ 6 * S ^ 4 * (δ + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S)) ≤
      S⁻¹ ^ 8 / 2)
    (h_param_bound : (k : ℝ) * (k + 1) / parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) (hS : 1 ≤ S) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S)) × G =>
        ¬ (construct_lattice_instance_additive_combinatorics_sieve (G := G) w.A Y N' (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S) t (1 / 2 + e.toNNReal) hY hN h_bound_le_y hk ht hθ hθ₁ x).good_function_structure_probabilistic_independence_bounds P).card
        : ℝ) / Fintype.card (Fin k → (Bool × Fin (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S)) × G) ≤ S⁻¹ ^ 8 ∧
    (∑ x : Fin k → (Bool × Fin (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S)) × G,
        if (construct_lattice_instance_additive_combinatorics_sieve (G := G) w.A Y N' (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S) t (1 / 2 + e.toNNReal) hY hN h_bound_le_y hk ht hθ hθ₁ x).good_function_structure_probabilistic_independence_bounds P
        then dist ((construct_lattice_instance_additive_combinatorics_sieve (G := G) w.A Y N' (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S) t (1 / 2 + e.toNNReal) hY hN h_bound_le_y hk ht hθ hθ₁
            x).sieve_vector_construction P (w.A.res P) (w.cone_module_from_family P n ![om, om] ![convolution_arg_2, convolution_arg]))
          (w.cone_module_from_family P n ![scaled_error_bound_gamma (adjusted_difference t ((k : ℝ) * t)) e om, error_bound_no_gamma e om] ![convolution_arg_2, convolution_arg]) else 0) /
      Fintype.card (Fin k → (Bool × Fin (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S)) × G) ≤ S⁻¹ ^ 8 := by
  set H' := parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S with h_apply_3
  set D := construct_lattice_instance_additive_combinatorics_sieve (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN h_bound_le_y hk ht hθ hθ₁ with hD
  set height_transfer_under_map : (Fin k → (Bool × Fin H') × G) → Prop := fun x => injective_classification_in_set (character_evaluation_onepoint (P : ℕ) Y H' G) (complement_set_one_point (P : ℕ) H' k) x
    with h_remaining_21
  have h_good_bounds_2 : ∀ x, height_transfer_under_map x → (D x).good_function_structure_probabilistic_independence_bounds P := fun x hx =>
    (lattice_short_vector_iff_collision w.A hY hN h_bound_le_y hk ht hθ hθ₁ evals_vanish h_diag h_reindex x).2 (by rw [injective_on_valid_configurations hk hx]; exact hx)
  have h_log_cubed_eq_2 := filter_avoidance_bound (G := G) h_bound_le_y hk evals_vanish h_diag h_reindex
  have h_claim_5 : (0 : ℝ) < Fintype.card (Fin k → (Bool × Fin H') × G) := by
    have : Nonempty (Fin k → (Bool × Fin H') × G) := ⟨default_injective_embedding hk⟩
    exact_mod_cast Fintype.card_pos
  have hS2 : (1 : ℝ) ≤ 20 * S ^ 2 := by nlinarith
  have zero_character_bounded_denominator : 0 ≤ (k : ℝ) * (k + 1) / H' := by positivity
  have integral_valued_implies_bounded_denominator : (k : ℝ) * (k + 1) / H' ≤ S⁻¹ ^ 8 / 2 := by
    calc (k : ℝ) * (k + 1) / H' ≤ (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := le_mul_of_one_le_right zero_character_bounded_denominator hS2
      _ ≤ S⁻¹ ^ 8 / 2 := h_param_bound
  have h_inv_submult : 0 ≤ S⁻¹ ^ 8 := by positivity
  have roots_finset_card_le : ((Finset.univ.filter fun x => ¬ (D x).good_function_structure_probabilistic_independence_bounds P).card : ℝ) ≤
      (Finset.univ.filter fun x => ¬ height_transfer_under_map x).card := by
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact fun h => hx (h_good_bounds_2 x h)
  refine ⟨?_, ?_⟩
  · calc ((Finset.univ.filter fun x => ¬ (D x).good_function_structure_probabilistic_independence_bounds P).card : ℝ) / Fintype.card (Fin k → (Bool × Fin H') × G)
        ≤ (Finset.univ.filter fun x => ¬ height_transfer_under_map x).card / Fintype.card (Fin k → (Bool × Fin H') × G) :=
          div_le_div_of_nonneg_right roots_finset_card_le h_claim_5.le
      _ ≤ (k : ℝ) * (k + 1) / H' := h_log_cubed_eq_2
      _ ≤ S⁻¹ ^ 8 := by linarith
  · have cone_module_eq : w.cone_module_from_family P n ![scaled_error_bound_gamma (adjusted_difference t ((k : ℝ) * t)) e om, error_bound_no_gamma e om] ![convolution_arg_2, convolution_arg] =
        (w.core P).core_morphism_map (mollifier_function_construction (w.sys P h7) n (composition_measurable_bounded_integrals t ((k : ℝ) * t) e om) convolution_arg_2 ⊞₂
          mollifier_function_construction (w.sys P h7) n (base_error_term e om) convolution_arg) := by
      simp only [main_construction_data_additive_combinatorics_sieve.cone_module_from_family, fin_two_sum_eq_pair_add, main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7, Core.additive_probabilistic_independence_bounds, composition_measurable_bounded_integrals, base_error_term,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    set h_mollifier_conv := mollifier_function_construction (w.sys P h7) n (composition_measurable_bounded_integrals t ((k : ℝ) * t) e om) convolution_arg_2 ⊞₂ mollifier_function_construction (w.sys P h7) n (base_error_term e om) convolution_arg
      with h_proof
    set d : (Fin k → (Bool × Fin H') × G) → ℝ := fun y => dist (((k : ℝ) * t).toNNReal⁻¹ •
        (weighted_sum_from_classification (P : ℕ) (character_evaluation_onepoint (P : ℕ) Y H' G)
          (combined_measure_element (w.sys P h7) n om convolution_arg_2 convolution_arg t e Y N' H' (three_element_test_set Y N') G) y).support_pair
            ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 (P : ℕ)) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 (P : ℕ)))) h_mollifier_conv with hd
    have reduce_polynomial_identity_to_S : ∀ x, (D x).good_function_structure_probabilistic_independence_bounds P → dist ((D x).sieve_vector_construction P (w.A.res P) (w.cone_module_from_family P n ![om, om] ![convolution_arg_2, convolution_arg]))
        (w.cone_module_from_family P n ![scaled_error_bound_gamma (adjusted_difference t ((k : ℝ) * t)) e om, error_bound_no_gamma e om] ![convolution_arg_2, convolution_arg]) = d (ensure_injective_map Y H' hk x) := by
      intro x hx
      rw [core_evaluation_identity w h7 ![convolution_arg_2, convolution_arg] hY hN h_bound_le_y hk ht hθ hθ₁ x hx, cone_module_eq, (w.core P).core_map_is_isometry.dist_eq]
      rfl
    have modular_diff_hyp : ∀ y, d y ≤ 20 * S ^ 2 := fun y => dist_bound_20M_sq F y
    have moller_character_formula : ∀ y, 0 ≤ d y := fun y => dist_nonneg
    have s_pow_20_pos : (0 : ℝ) ≤ 20 * S ^ 2 := by positivity
    have log_height_bound : ∀ x, (if (D x).good_function_structure_probabilistic_independence_bounds P then dist ((D x).sieve_vector_construction P (w.A.res P) (w.cone_module_from_family P n ![om, om] ![convolution_arg_2, convolution_arg]))
        (w.cone_module_from_family P n ![scaled_error_bound_gamma (adjusted_difference t ((k : ℝ) * t)) e om, error_bound_no_gamma e om] ![convolution_arg_2, convolution_arg]) else 0) ≤
        (if height_transfer_under_map x then d x else 0) + (if height_transfer_under_map x then 0 else 20 * S ^ 2) := by
      intro x
      by_cases hg : (D x).good_function_structure_probabilistic_independence_bounds P <;> by_cases hx : height_transfer_under_map x
      · rw [if_pos hg, if_pos hx, if_pos hx, reduce_polynomial_identity_to_S x hg, injective_on_valid_configurations hk hx, add_zero]
      · rw [if_pos hg, if_neg hx, if_neg hx, reduce_polynomial_identity_to_S x hg, zero_add]; exact modular_diff_hyp _
      · rw [if_neg hg, if_pos hx, if_pos hx, add_zero]; exact moller_character_formula x
      · rw [if_neg hg, if_neg hx, if_neg hx, zero_add]; exact s_pow_20_pos
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin k → (Bool × Fin H') × G))) => log_height_bound x
    rw [Finset.sum_add_distrib] at hsum
    have h2 : (∑ x : Fin k → (Bool × Fin H') × G, if height_transfer_under_map x then (0 : ℝ) else 20 * S ^ 2) =
        20 * S ^ 2 * (Finset.univ.filter fun x => ¬ height_transfer_under_map x).card := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2] at hsum
    have construction_bound := expected_squared_distance_bound F
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ] at construction_bound
    have hj := mean_le_rms_inequality_additive_combinatorics_sieve (fun x => if height_transfer_under_map x then d x else 0)
      (fun x => by by_cases hx : height_transfer_under_map x <;> simp only [hx, if_true, if_false] <;> [exact moller_character_formula x; exact le_rfl])
    have hsq : ∀ x, (if height_transfer_under_map x then d x else 0) ^ 2 = if height_transfer_under_map x then d x ^ 2 else 0 := fun x => by
      by_cases hx : height_transfer_under_map x <;> simp [hx]
    simp only [hsq] at hj
    have hA : (∑ x, if height_transfer_under_map x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) ≤ S⁻¹ ^ 8 / 2 := by
      refine hj.trans ((Real.sqrt_le_sqrt ?_).trans h_sqrt_bound_20)
      simpa only [one_div] using construction_bound
    have hB : (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ height_transfer_under_map x).card : ℝ) /
        Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ S⁻¹ ^ 8 / 2 := by
      calc (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ height_transfer_under_map x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) ≤ (20 * S ^ 2) * ((k : ℝ) * (k + 1) / H') :=
            mul_le_mul_of_nonneg_left h_log_cubed_eq_2 s_pow_20_pos
        _ = (k : ℝ) * (k + 1) / H' * (20 * S ^ 2) := by ring
        _ ≤ S⁻¹ ^ 8 / 2 := h_param_bound
    calc _ ≤ ((∑ x, if height_transfer_under_map x then d x else 0) + 20 * S ^ 2 * (Finset.univ.filter fun x => ¬ height_transfer_under_map x).card) /
          Fintype.card (Fin k → (Bool × Fin H') × G) := div_le_div_of_nonneg_right hsum h_claim_5.le
      _ = (∑ x, if height_transfer_under_map x then d x else 0) / Fintype.card (Fin k → (Bool × Fin H') × G) +
          (20 * S ^ 2) * (((Finset.univ.filter fun x => ¬ height_transfer_under_map x).card : ℝ) /
            Fintype.card (Fin k → (Bool × Fin H') × G)) := by ring
      _ ≤ S⁻¹ ^ 8 / 2 + S⁻¹ ^ 8 / 2 := add_le_add hA hB
      _ = S⁻¹ ^ 8 := by ring


theorem siegel_lemma_holds : galois_field_diophantine_approximation_property := by
  refine ⟨300, ?_⟩
  intro w ω S G hR t k Y B i₀ n N' _ ht hk hY volume_real_thin_eq etale_lifting_3 hBS hn hq hlq
  have hS : (100 : ℝ) ≤ S := hR.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have hq' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := by exact_mod_cast hq
  have h_l_eq_q : Real.log ((Y : ℝ) * N') ≤ S / 2 := by exact_mod_cast hlq
  have h_approximation_5 : ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) := fun P hP => by
    have h1 := volume_real_thin_eq P hP
    rwa [← inv_pow] at h1
  have num := fun P (hP : P ∈ ω.S) =>
    parameter_constraints_construction_threshold_bounds_2.main_multiconstraint_bound hS ht hk hY (h_approximation_5 P hP).1 (h_approximation_5 P hP).2 hq' h_l_eq_q
  obtain ⟨⟨hnS, -, height_eq_one_when_in_ring, k_at_least_three, -, -, nonvanishing_log_representation⟩, ⟨one_le_h, -, h_bound_le_y, -, -, -⟩, ⟨h_bound_plus_kappa, hN2, scaled_k_pow8_eq, quadratic_form_decomp⟩, -, -, -⟩ := num P₀ hP₀
  have hζ1 : (S ^ 300)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  refine ⟨?_, main_construction_under_size_conditions h_bound_plus_kappa hN2 hS1 quadratic_form_decomp volume_real_thin_eq hζ1 hq⟩
  intro om hom hle reduce_polynomial_identity_to_S _
  set e : ℝ := 1 / (2 * (B : ℝ)) with he
  have hB : (2 : ℝ) ≤ B := by exact_mod_cast etale_lifting_3
  have he0 : 0 < e := by positivity
  have h_component_weight_3 : e ≤ 1 / 4 := by
    rw [he]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hyps : hypothesis_bundle_sequence_construction_and_weighted_identities t ((k : ℝ) * t) e S k i₀ n om :=
    { good_regime_t_positive := by linarith
      k_pos := by omega
      log_sum_expansion := rfl
      chain_edge_lengths_positive := he0
      linear_log_cubic_bound := h_component_weight_3
      h_threshold_8 := by
        have h1 : (1 : ℝ) / (2 * e) = B := by rw [he]; field_simp
        rw [h1]; exact_mod_cast hn
      iterative_join := hom
      product_bound_approximation_growth_bounds := hle
      h_om_monotone := reduce_polynomial_identity_to_S }
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have h1 : (7 : ℝ) < Y := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
    have h2 := (h_approximation_5 P hP).1
    have h3 : 7 < Y := by exact_mod_cast h1
    omega
  have hex : ∀ P (hP : P ∈ ω.S), ∃ convolution_arg_2 convolution_arg : product_finite_type → ZMod ((P : ℕ) ^ n),
      valid_modular_assignment (parameter_constraints_construction_threshold_bounds_2.ratio_P_n_Nprime P n N') ![convolution_arg_2, convolution_arg] (paired_index_functions_vector Y N') ∧
      ∀ᶠ I in Filter.atTop, ∀ [Fintype (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) I)],
        Nonempty (sieve_hypotheses_structure (w.sys P (h7 P hP)) n convolution_arg_2 convolution_arg t ((k : ℝ) * t) e S k i₀ om (three_element_test_set Y N')
          (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) I) Y N' (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S) (parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound S k) (1 / k)
          (S⁻¹ ^ 30) S (parameter_constraints_construction_threshold_bounds_2.final_sqrt_bound S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) := by
    intro P hP
    obtain ⟨⟨main_obtain, hnp, val_eq_one_2, two_k_le_38kq, theorem_implies, y_le_p, imaginary_part_lower⟩, ⟨height_ge_one, h_second_tuple, term_jksuae, h_diag, h_reindex, p_minus_y_bound⟩, ⟨h_triple_component, h_n2_applied, -, -⟩,
      ⟨h_prime_contains, hQ, -, hτ, -, -, e_le_tau_pow⟩, ⟨h_nonneg_36, h_sum_log_bound_3, hδ1, h_log_bound_11⟩, -⟩ := num P hP
    exact main_existence_theorem_additive_combinatorics_sieve_5 (w.sys P (h7 P hP)) w.rational_linear_map_integrality hyps h_triple_component h_n2_applied y_le_p hQ h_prime_contains hS1 main_obtain hnp imaginary_part_lower val_eq_one_2
      (by omega) term_jksuae p_minus_y_bound h_log_bound_11 (by positivity) h_reindex two_k_le_38kq theorem_implies hτ e_le_tau_pow h_nonneg_36 h_sum_log_bound_3 hδ1 (by positivity)
  choose convolution_arg_2 convolution_arg hE hI using hex
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ I in Filter.atTop, ∀ P ∈ ω.S, ∀ hP : P ∈ ω.S,
      ∀ [Fintype (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) I)],
        Nonempty (sieve_hypotheses_structure (w.sys P (h7 P hP)) n (convolution_arg_2 P hP) (convolution_arg P hP) t ((k : ℝ) * t) e S k i₀ om
          (three_element_test_set Y N') (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) I) Y N' (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S) (parameter_constraints_construction_threshold_bounds_2.sqrt_nX_bound S k)
          (1 / k) (S⁻¹ ^ 30) S (parameter_constraints_construction_threshold_bounds_2.final_sqrt_bound S P n Y N') ((S⁻¹ ^ 30) ^ 2 / 4) (S⁻¹ ^ 30)) :=
    (Filter.eventually_all_finset ω.S).2 fun P hP => (hI P hP).mono fun I hx _ => hx
  obtain ⟨I, h_ideal_power_bound⟩ := homogeneous_form_eval_diophantine_approximation_main_2.exists
  haveI : Finite (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) I) := Lift.lift_finite_index_set _ _
  letI : Fintype (Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) I) := Fintype.ofFinite _
  haveI : NeZero (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S) := ⟨by omega⟩
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0) := by positivity
  have hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ he0.le]
    linarith
  refine ⟨Fin k → (Bool × Fin (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S)) × Lift.renaming_subgroup_2 (coordinate_projection_probabilistic_independence_bounds (three_element_test_set Y N')) I, inferInstance,
    ⟨default_injective_embedding scaled_k_pow8_eq⟩, construct_lattice_instance_additive_combinatorics_sieve w.A Y N' (parameter_constraints_construction_threshold_bounds_2.threshold_Y_S Y S) t (1 / 2 + e.toNNReal) h_bound_plus_kappa hN2 h_bound_le_y scaled_k_pow8_eq height_of_finite_family_nonneg hθ hθ₁, ?_⟩
  intro P hP
  obtain ⟨F⟩ := h_ideal_power_bound P hP hP
  obtain ⟨⟨-, -, -, -, -, evals_vanish, -⟩, ⟨-, -, -, h_diag, h_reindex, -⟩, -, ⟨-, -, -, -, h_tau_in_s, -, -⟩, -, ⟨h_sqrt_bound_20, h_param_bound⟩⟩ := num P hP
  have reduce_polynomial_identity_to_S := large_sieve_density_bound w (h7 P hP) F h_bound_plus_kappa hN2 h_bound_le_y scaled_k_pow8_eq height_of_finite_family_nonneg hθ hθ₁ evals_vanish h_diag h_reindex h_sqrt_bound_20 h_param_bound hS1
  refine ⟨reduce_polynomial_identity_to_S.1, ![convolution_arg_2 P hP, convolution_arg P hP], ⟨(hE P hP).1, fun α => ((hE P hP).2 α).trans h_tau_in_s⟩, reduce_polynomial_identity_to_S.2⟩

end additive_combinatorics_sieve
