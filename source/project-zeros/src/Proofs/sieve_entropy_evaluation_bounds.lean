module

public import Proofs.zmod_tuple_bijections
public import Proofs.tower_shift_distance_bound
public import Proofs.decoupling_estimate_bound
public import Proofs.approximation_distance_bound_6
public import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_coefficient_and_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem cubic_inverse_sqrt_bound {T h : ℝ} (hT : 1 ≤ T) (hh : Real.sqrt h ≤ T) :
    (T ^ 3)⁻¹ + Real.sqrt (2 * (T ^ 3)⁻¹ + 2 * (T ^ 3)⁻¹ * Real.sqrt h) ≤ 3 / T := by
  have valuation_subring_integral : 0 < T := by linarith
  set t : ℝ := (T ^ 3)⁻¹ with ht
  have height_of_finite_family_nonneg : 0 ≤ t := by positivity
  have htT : t * T = (T ^ 2)⁻¹ := by
    rw [ht, show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ valuation_subring_integral.ne', mul_one]
  have h1 : t * Real.sqrt h ≤ t * T := mul_le_mul_of_nonneg_left hh height_of_finite_family_nonneg
  have h2 : t * 1 ≤ t * T := mul_le_mul_of_nonneg_left hT height_of_finite_family_nonneg
  have h4 : (2 / T) ^ 2 = 4 * (t * T) := by rw [htT]; ring
  have hsq : 2 * t + 2 * t * Real.sqrt h ≤ (2 / T) ^ 2 := by rw [h4]; nlinarith
  have hs : Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 2 / T :=
    calc Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ Real.sqrt ((2 / T) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 / T := Real.sqrt_sq (by positivity)
  have h_div_le_self_3 : t ≤ 1 / T := by
    rw [ht, one_div]
    have h3 : T ≤ T ^ 3 :=
      calc T = T * 1 := (mul_one T).symm
        _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT) valuation_subring_integral.le
        _ = T ^ 3 := by ring
    exact inv_anti₀ valuation_subring_integral h3
  calc t + Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 1 / T + 2 / T := add_le_add h_div_le_self_3 hs
    _ = 3 / T := by ring

theorem lower_bound_six_over_t (sc : sieve_parameter_context) (hT : (100 : ℝ) ≤ sc.T) : 6 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := by
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  show 6 / sc.T ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 4))
  rw [show ((1 / 3 : ℝ) ^ 4) = 1 / 81 by norm_num]
  have lam_ge_hundred : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
    rw [← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have eval_sum_result : (10 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← lam_ge_hundred]
    exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h80 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (80 / 81 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have hsplit : sc.T ^ (80 / 81 : ℝ) = sc.T * sc.T ^ (-(1 / 81 : ℝ)) := by
    rw [show (80 / 81 : ℝ) = 1 + -(1 / 81) by norm_num, Real.rpow_add valuation_subring_integral, Real.rpow_one]
  rw [div_le_iff₀ valuation_subring_integral, mul_comm, ← hsplit]
  linarith

theorem entropy_upper_bound_filter_coefficient_and_approximation {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {T : ℝ}
    (hQ : ∀ i, Real.log (Q i) ≤ T) {B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q} (hB : Loc B) :
    H B ≤ (κ * (m + 1) : ℝ) * T := by
  classical
  refine (additive_combinatorics_sieve.entropy_upper_bound_log_card hB).trans ?_
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
  calc ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2) ≤ ∑ _α : is_norm_on_R2 κ m, T := Finset.sum_le_sum fun α _ => hQ α.2
    _ = (κ * (m + 1) : ℝ) * T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

theorem evaluation_decomposition_via_projection {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (is_norm_on_R2 κ m → ℤ)) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : is_norm_on_R2 κ m, approximation_data_field_sieve_construction w (ZMod (Q α.2))) (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q)
    (X : product_finite_type → lifted_state 𝓔 N) (h : uniform_random_variable (shifted_pair B X)) :
    (project_shifted_filter (N := N) 𝓔 J).Y X =
      preserves_truncation X ((approximation_data_field_sieve_construction.iInf_mem_x J).Y (fun o => shift_by_integer_modulus 1 (B o) (X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) := by
  refine (approximation_data_field_sieve_construction.proj_y_action_decomp_via_proj (matrix_word_data.perturbed_element_construction (1 : ℝ≥0) Prod.fst (matrix_word_data.preimage_2 (fun p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N =>
    shift_by_integer_modulus 1 p.1 p.2) shift_map_is_bijective (approximation_data_field_sieve_construction.iInf_mem_x J))) B X h).trans ?_
  show preserves_truncation X ((matrix_word_data.preimage_2 (fun p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N => shift_by_integer_modulus 1 p.1 p.2) shift_map_is_bijective
    (approximation_data_field_sieve_construction.iInf_mem_x J)).Y (shifted_pair B X) ⊞₂ (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (shifted_pair B X o).1)) = _
  rw [one_smul]
  rfl

theorem evaluation_distance_bound_filter_coefficient_and_approximation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    {Q Q₂ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q₂ i)]
    (P : approximation_data_field_sieve_construction w (ultrametric_germ_davenport (κ := κ) Q)) (P₂ : approximation_data_field_sieve_construction w (ultrametric_germ_davenport (κ := κ) Q₂)) {B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q} {X : product_finite_type → lifted_state 𝓔 N}
    {V : product_finite_type → ultrametric_germ_davenport (κ := κ) Q₂} (hBX : uniform_random_variable (shifted_pair B X)) (deriv_u_eq_one : uniform_random_variable V) (hV : Indep V (shifted_pair B X)) {t : ℝ}
    (hd : ∀ D : product_finite_type → ultrametric_germ_davenport (κ := κ) Q₂, uniform_random_variable (fun o => (B o, X o, D o)) →
      dist (P.Y (fun o => shift_by_integer_modulus 1 (B o) (X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D)
        (P₂.Y (fun o => shift_by_integer_modulus 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant D) ≤ t)
    (hip : inner_product_form (P.Y (fun o => shift_by_integer_modulus 1 (B o) (X o))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ t) :
    dist (preserves_truncation X (P.Y (fun o => shift_by_integer_modulus 1 (B o) (X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B))
      (preserves_truncation X (P₂.Y (fun o => shift_by_integer_modulus 1 (V o) (X o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V)) ≤
      t + Real.sqrt (2 * t + 2 * t * Real.sqrt (H B)) := by
  classical
  have hX : uniform_random_variable X := independent_family_measure.pair_independent_snd hBX
  have poly_inequality : Indep V X := hV.mono (independent_family_measure.indep_self V) (independent_family_measure.indep_right B X)
  have proper_analytic_action_26 : uniform_random_variable (shifted_pair V X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨deriv_u_eq_one, hX, poly_inequality⟩
  obtain ⟨ι, hι⟩ : ∃ ι : ultrametric_germ_davenport (κ := κ) Q → ultrametric_germ_davenport (κ := κ) Q₂,
      ι = fun (b : ultrametric_germ_davenport (κ := κ) Q) (α : is_norm_on_R2 κ m) => (((b α).val : ℕ) : ZMod (Q₂ α.2)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : product_finite_type → ultrametric_germ_davenport (κ := κ) Q₂, D = fun o => V o - ι (B o) := ⟨_, rfl⟩
  have h_ideal_restrict_eq : (fun o => D o + ι (B o)) = V := by
    funext o
    rw [hD]
    exact sub_add_cancel _ _
  have hU : uniform_random_variable fun o => (B o, X o, D o) := by
    let e : ultrametric_germ_davenport (κ := κ) Q₂ × (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) ≃ ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N × ultrametric_germ_davenport (κ := κ) Q₂ :=
      { toFun := fun p => (p.2.1, p.2.2, p.1 - ι p.2.1)
        invFun := fun p => (p.2.2 + ι p.1, (p.1, p.2.1))
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := uniform_random_variable.comp (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨deriv_u_eq_one, hBX, hV⟩) (probabilistic_independence_bounds.equiv_is_valid e)
    rw [hD]
    exact h
  have hres : (fun o => shift_by_integer_modulus (𝓔 := 𝓔) (N := N) 1
      (fun α : is_norm_on_R2 κ m => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) = fun o => shift_by_integer_modulus 1 (V o) (X o) := by
    funext o
    congr 1
    funext α
    rw [hD, hι]
    simp
  have hd' := hd D hU
  rw [hres] at hd'
  have hs := jacobian_chart_compatibility_lifting.distance_bound_with_tower_shift w.A hU ι
    (a := (matrix_word_data.preimage_2 (fun p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N => shift_by_integer_modulus 1 p.1 p.2) shift_map_is_bijective P).Y (shifted_pair B X))
    (a₂ := (matrix_word_data.preimage_2 (fun p : ultrametric_germ_davenport (κ := κ) Q₂ × lifted_state 𝓔 N => shift_by_integer_modulus 1 p.1 p.2) shift_map_is_bijective P₂).Y (shifted_pair V X))
    ((matrix_word_data.preimage_2 _ shift_map_is_bijective P).mean _ hBX) ((matrix_word_data.preimage_2 _ shift_map_is_bijective P).fix _ hBX)
    ((matrix_word_data.preimage_2 _ shift_map_is_bijective P₂).mean _ proper_analytic_action_26)
    (by rw [h_ideal_restrict_eq]; exact (matrix_word_data.preimage_2 _ shift_map_is_bijective P₂).fix _ proper_analytic_action_26) hd' hip
  rw [h_ideal_restrict_eq] at hs
  exact hs.2.1

theorem main_existence_theorem_filter_coefficient_and_approximation (hH : uniform_nonempty_property) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J' : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q' α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
      matrix_word_data.corner_distance_structure (project_shifted_filter (N := N) 𝓔 fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
        (project_shifted_filter (N := N) 𝓔 fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (zmod_equidistribution_main.sieve_decay_power sc 4) := by
  classical
  obtain ⟨C₁, c₁, mono_bound_result⟩ := decoupling_bounds.main_decoupling_bound hH 3
  obtain ⟨C₂, c₂, h_intro_var_10⟩ := decoupling_bounds.finite_support_union hH 3
  refine ⟨max C₁ C₂, max (max c₁ c₂) 3, ?_⟩
  intro C c hC hc w sc g h_infimum_bound_2 ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq Q _ hQ pair_second_component J Q' _ hQ' log_q_bound_6 J' X
    hX
  have hC₁ : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hC₂ : C₂ ≤ C := le_trans (le_max_right _ _) hC
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have pow_eq_tau : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.theta_power_le_threshold
  have h_matrix_eq_2 : (κ : ℝ) * (m + 1) ≤ sc.T := by
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.m_le_r).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have height_bound : ∀ {Q₀ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q₀ i)],
      (∀ i, Real.log (Q₀ i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) → ∀ B₀ : product_finite_type → ultrametric_germ_davenport (κ := κ) Q₀, Loc B₀ →
      Real.sqrt (H B₀) ≤ sc.T := by
    intro Q₀ _ prod_monic B₀ hB₀
    have h := entropy_upper_bound_filter_coefficient_and_approximation Q₀ (fun i => (prod_monic i).trans pow_eq_tau) hB₀
    have h2 : H B₀ ≤ sc.T ^ 2 := h.trans (by nlinarith)
    calc Real.sqrt (H B₀) ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt h2
      _ = sc.T := Real.sqrt_sq (by linarith)
  obtain ⟨Q₂, hQ₂, K, hK⟩ := h_intro_var_10 C c hC₂ hc₂ w sc g h_infimum_bound_2 ε Θ r κ m N ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq
    (fun i => max (Q i) (Q' i)) (fun i => by
      show Real.log ((max (Q i) (Q' i) : ℕ) : ℝ) ≤ _
      rcases le_total (Q i) (Q' i) with h | h
      · rw [max_eq_right h]; exact log_q_bound_6 i
      · rw [max_eq_left h]; exact pair_second_component i)
  obtain ⟨B, h_bounded_2, hBX⟩ := exists_independent_rename (ultrametric_germ_davenport (κ := κ) Q) hX.1
  have h_proper_action_21 : uniform_random_variable (shifted_pair B X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_bounded_2, hX, hBX⟩
  obtain ⟨B', proper_analytic_data_4, h_surj_8⟩ := exists_independent_rename (ultrametric_germ_davenport (κ := κ) Q') h_proper_action_21.1
  have h_indep_pair_5 : uniform_random_variable (shifted_pair B' (shifted_pair B X)) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨proper_analytic_data_4, h_proper_action_21, h_surj_8⟩
  obtain ⟨V, deriv_u_eq_one, v_continuous_on⟩ := exists_independent_rename (ultrametric_germ_davenport (κ := κ) Q₂) h_indep_pair_5.1
  have hB'X : Indep B' X := h_surj_8.mono (independent_family_measure.indep_self B') (independent_family_measure.indep_right B X)
  have h_proper_analytic_action_5 : uniform_random_variable (shifted_pair B' X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨proper_analytic_data_4, hX, hB'X⟩
  have h_indep_shifted_8 : Indep V (shifted_pair B X) :=
    v_continuous_on.mono (independent_family_measure.indep_self V) (independent_family_measure.indep_right B' (shifted_pair B X))
  have h_indep_shifted_pair_7 : Indep V (shifted_pair B' X) := v_continuous_on.mono (independent_family_measure.indep_self V) (fun ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2⟩)
  have hs₁ := evaluation_distance_bound_filter_coefficient_and_approximation (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x K) h_proper_action_21 deriv_u_eq_one h_indep_shifted_8
    (hK Q hQ (fun i => le_max_left _ _) J B X)
    (mono_bound_result C c hC₁ hc₁ w sc g h_infimum_bound_2 ε Θ r κ m N ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq Q hQ pair_second_component J B X h_proper_action_21)
  have hs₂ := evaluation_distance_bound_filter_coefficient_and_approximation (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x K) h_proper_analytic_action_5 deriv_u_eq_one h_indep_shifted_pair_7
    (hK Q' hQ' (fun i => le_max_right _ _) J' B' X)
    (mono_bound_result C c hC₁ hc₁ w sc g h_infimum_bound_2 ε Θ r κ m N ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_lifted_eval_bound h_log_pow_eq Q' hQ' log_q_bound_6 J' B' X h_proper_analytic_action_5)
  rw [evaluation_decomposition_via_projection 𝓔 _ B X h_proper_action_21, evaluation_decomposition_via_projection 𝓔 _ B' X h_proper_analytic_action_5]
  refine (dist_triangle_right _ _ (preserves_truncation X ((approximation_data_field_sieve_construction.iInf_mem_x K).Y (fun o => shift_by_integer_modulus 1 (V o) (X o)) ⊞₂
    kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V))).trans ?_
  calc _ ≤ 3 / sc.T + 3 / sc.T :=
        add_le_add (hs₁.trans (cubic_inverse_sqrt_bound analytic_approx (height_bound pair_second_component B h_bounded_2.1))) (hs₂.trans (cubic_inverse_sqrt_bound analytic_approx (height_bound log_q_bound_6 B' proper_analytic_data_4.1)))
    _ = 6 / sc.T := by ring
    _ ≤ zmod_equidistribution_main.sieve_decay_power sc 4 := lower_bound_six_over_t sc sc.sc_T_lower_bound

end spectral_character_approximation.Filter.filter_coefficient_and_approximation
