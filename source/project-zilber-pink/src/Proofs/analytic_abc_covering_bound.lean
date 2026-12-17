import Mathlib
import Proofs.abc_approximation_bounds
import Proofs.coverable_bound_monotonicity
import Proofs.taylor_remainder_bound
import Proofs.pigeonhole_log_shift
import Proofs.zero_count_bound
import Proofs.abc_approximation_bounds_3
import Proofs.complex_norm_approximation_bounds
import Proofs.conditional_truncation_abc
import Proofs.complex_zero_bounds
import Proofs.log_ratio_counting_bounds
import Proofs.complex_counting_estimate

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_counting_estimates

open Metric

set_option maxHeartbeats 400000 in
theorem analytic_coefficient_bound_abc_counting_estimates (μ : ℕ) (κ : ℝ) (m p : ℕ) (hκ : 1 ≤ κ) : ∃ C : ℝ,
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (obtain_laurent : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball obtain_laurent (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball obtain_laurent (scaled_length μ κ * ρ), rank_bound_inequality μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball obtain_laurent (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      auxiliary_structure_for_height_bound c r η (ball obtain_laurent (scaled_length μ κ * ρ / 2)) (C * r⁻¹ ^ 2 * Real.log (1 / η)) := by
  classical
  have h_sigma_exists_2 := sig_pos μ
  have hσ2 := sig_at_most_half μ
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  set polynomial_closure : ℝ := 1 + (p : ℝ) * m * μ with hZc
  set power_bound_property : ℝ := ((μ : ℝ) + 1) ^ p with hKc
  set transfer_data_structure_weight_decomposition_proximity : ℝ := 4 + (p : ℝ) * ((μ : ℝ) + 1) ^ 2 * (8 * μ + 14) with hBc
  set Q_nonneg_diagonal : ℝ := 100 / sig μ ^ 2 with h_log_height_nonneg_2
  have h_one_le_7 : 1 ≤ polynomial_closure := by
    have : (0 : ℝ) ≤ (p : ℝ) * m * μ := by positivity
    rw [hZc]
    linarith
  have h_power_bound_7 : 0 ≤ power_bound_property := by positivity
  have h_weight_nonneg_2 : 0 ≤ transfer_data_structure_weight_decomposition_proximity := by positivity
  have h_nonneg_25 : 0 ≤ Q_nonneg_diagonal := by positivity
  refine ⟨polynomial_closure * (1 + power_bound_property + transfer_data_structure_weight_decomposition_proximity * Q_nonneg_diagonal), ?_⟩
  intro ι _ J _ c obtain_laurent ρ r η hp hm hρ h_p_divides hnz hr h_r_le_r_pow4 hη h_extra_58
  have hθ : 0 < scaled_length μ κ := positive_abc_approximation_bounds μ κ hκ
  have h_theta_le_bound : scaled_length μ κ ≤ 1 / (16 * κ) := combined_norm_upper_bound μ κ hκ
  have theta_kappa_eq_one : scaled_length μ κ ≤ 1 / 16 := h_theta_le_bound.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set θ := scaled_length μ κ with h_theta_def
  have hX := log_one_over_eta_ge_one hη h_extra_58
  have hR := inverse_square_ge_sixteen hr h_r_le_r_pow4
  set X := Real.log (1 / η) with h_ratio_quantity_eq
  set galois_root_adjoin := r⁻¹ ^ 2 with valuation_compat
  let P : ∀ a, J a → Prop := fun a α => ¬ ∀ z ∈ ball obtain_laurent (3 * ρ), c a z α = 0
  have rank_bound_on_ball : ∀ a α, P a α → ∀ ζ ∈ ball obtain_laurent (θ * ρ), rank_bound_inequality μ κ ρ (fun z => c a z α) ζ :=
    fun a α h => (h_p_divides a α).resolve_left h
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a α, ¬ P a α → ∀ z ∈ ball obtain_laurent (3 * ρ), c a z α = 0 := fun a α h => not_not.1 h
  have h_ball_subset_3 : ball obtain_laurent (θ * ρ) ⊆ ball obtain_laurent (3 * ρ) := ball_subset_ball (by nlinarith)
  have h_ball_subset_5 : ball obtain_laurent (θ * ρ / 2) ⊆ ball obtain_laurent (θ * ρ) := ball_subset_ball (by nlinarith)
  have h_exists_alpha : ∀ a, ∃ α, P a α := fun a => by
    obtain ⟨α, z, hz, hc⟩ := hnz a
    exact ⟨α, fun h => hc (h z hz)⟩
  obtain ⟨dedekind_zeta_nonvanishing, h_zeta_prop_2, h_zero_set, h_finite_zero_set, h_finite_zero_set_2⟩ := existence_of_finite_zero_set c P μ κ ρ obtain_laurent hρ
    (fun a α h => rank_bound_on_ball a α h obtain_laurent (mem_ball_self (mul_pos hθ hρ))) hθ
  have hSig : (Fintype.card (Σ a, J a) : ℝ) ≤ p * m := by
    have : Fintype.card (Σ a, J a) ≤ p * m := by
      rw [Fintype.card_sigma]
      calc ∑ a, Fintype.card (J a) ≤ ∑ _a : ι, m := Finset.sum_le_sum fun a _ => hm a
        _ = Fintype.card ι * m := by simp
        _ ≤ p * m := Nat.mul_le_mul_right _ hp
    exact_mod_cast this
  have card_le_closure : (dedekind_zeta_nonvanishing.card : ℝ) ≤ polynomial_closure := by
    refine h_finite_zero_set.trans ?_
    rw [hZc]
    nlinarith
  have kernel_nonzero : dedekind_zeta_nonvanishing.Nonempty := ⟨obtain_laurent, h_zeta_prop_2⟩
  choose Z_satisfies_relation h_min_image_exists_2 h_min_image_4 using fun u : ℂ => dedekind_zeta_nonvanishing.exists_min_image (fun z => ‖u - z‖) kernel_nonzero
  have iterated_deriv_eq : ∀ u ∈ ball obtain_laurent (θ * ρ / 2), u ∉ dedekind_zeta_nonvanishing →
      0 < ‖u - Z_satisfies_relation u‖ ∧ ‖u - Z_satisfies_relation u‖ < θ * ρ / 2 := by
    intro u hu one_point_weighted_sum_probabilistic_independence_bounds
    refine ⟨norm_pos_iff.2 (sub_ne_zero.2 fun h => one_point_weighted_sum_probabilistic_independence_bounds (h ▸ h_min_image_exists_2 u)), ?_⟩
    refine lt_of_le_of_lt (h_min_image_4 u obtain_laurent h_zeta_prop_2) ?_
    simpa [dist_eq_norm] using hu
  set L : ℝ := 2 * ((μ : ℝ) + 1) / η with hL
  have saturation_subalgebra_3 : 8 ≤ L := by
    rw [hL, le_div_iff₀ hη]
    nlinarith
  have complexification_tensor_lift_2 : 1 ≤ L := by linarith
  have hLμ : (μ : ℝ) ≤ L * (η / 2) := by
    have : L * (η / 2) = (μ : ℝ) + 1 := by
      rw [hL]
      field_simp
    linarith
  let Nf : Fin (μ + 1) → ℤ := fun l => ((l : ℕ) : ℤ)
  have nf_exists : Function.Injective Nf := fun x y h => Fin.ext (Nat.cast_injective (R := ℤ) h)
  let sign_form : ℂ → ∀ a, Fin (μ + 1) → ℝ := fun ζ a l => ‖conditional_truncation (c a) (P a) l ζ‖
  let hypothesis_structure_nonzero_weights : ℂ → Prop := fun u => ∀ a, good_function_structure_probabilistic_independence_bounds (sign_form (Z_satisfies_relation u) a) Nf L (Real.log ‖u - Z_satisfies_relation u‖)
  let Flat : Set ℂ := {u | u ∈ ball obtain_laurent (θ * ρ / 2) ∧ u ∉ dedekind_zeta_nonvanishing ∧ 4 * κ * ‖u - Z_satisfies_relation u‖ ≤ η * ρ ∧ hypothesis_structure_nonzero_weights u}
  let Shell : Set ℂ :=
    {u | u ∈ ball obtain_laurent (θ * ρ / 2) ∧ u ∉ dedekind_zeta_nonvanishing ∧ ¬ (4 * κ * ‖u - Z_satisfies_relation u‖ ≤ η * ρ ∧ hypothesis_structure_nonzero_weights u)}
  have hcov : ball obtain_laurent (θ * ρ / 2) ⊆ ((↑dedekind_zeta_nonvanishing : Set ℂ) ∪ Flat) ∪ Shell := by
    intro u hu
    by_cases one_point_weighted_sum_probabilistic_independence_bounds : u ∈ dedekind_zeta_nonvanishing
    · exact Or.inl (Or.inl one_point_weighted_sum_probabilistic_independence_bounds)
    by_cases hF : 4 * κ * ‖u - Z_satisfies_relation u‖ ≤ η * ρ ∧ hypothesis_structure_nonzero_weights u
    · exact Or.inl (Or.inr ⟨hu, one_point_weighted_sum_probabilistic_independence_bounds, hF.1, hF.2⟩)
    · exact Or.inr ⟨hu, one_point_weighted_sum_probabilistic_independence_bounds, hF⟩
  have nat_matrix_to_int : auxiliary_structure_for_height_bound c r η (↑dedekind_zeta_nonvanishing : Set ℂ) polynomial_closure := by
    refine cover_decomposition_bound c r η (K := dedekind_zeta_nonvanishing) (fun x => {x.1}) ?_ ?_ fun x => Or.inr Set.subsingleton_singleton
    · rw [Fintype.card_coe]
      exact card_le_closure
    · intro u hu
      exact Set.mem_iUnion.2 ⟨⟨u, hu⟩, rfl⟩
  let kf : ℂ → ι → Fin (μ + 1) := fun u a =>
    if h : good_function_structure_probabilistic_independence_bounds (sign_form (Z_satisfies_relation u) a) Nf L (Real.log ‖u - Z_satisfies_relation u‖) then Classical.choose h else 0
  have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ u ∈ Flat, ∀ a,
      ‖c a u - (u - Z_satisfies_relation u) ^ (kf u a : ℕ) • conditional_truncation (c a) (P a) (kf u a) (Z_satisfies_relation u)‖ ≤
        η * (‖conditional_truncation (c a) (P a) (kf u a) (Z_satisfies_relation u)‖ * ‖u - Z_satisfies_relation u‖ ^ (kf u a : ℕ)) ∧
      0 < ‖conditional_truncation (c a) (P a) (kf u a) (Z_satisfies_relation u)‖ := by
    rintro u ⟨hu, one_point_weighted_sum_probabilistic_independence_bounds, h_cond_4, hG⟩ a
    obtain ⟨moller_character_formula, h_log_bound_33⟩ := iterated_deriv_eq u hu one_point_weighted_sum_probabilistic_independence_bounds
    have hg := hG a
    have hk : kf u a = Classical.choose hg := dif_pos hg
    have hspec := Classical.choose_spec hg
    rw [← hk] at hspec
    have hdom : ∀ l : Fin (μ + 1), l ≠ kf u a →
        L * ‖conditional_truncation (c a) (P a) l (Z_satisfies_relation u)‖ * ‖u - Z_satisfies_relation u‖ ^ (l : ℕ) ≤
          ‖conditional_truncation (c a) (P a) (kf u a) (Z_satisfies_relation u)‖ * ‖u - Z_satisfies_relation u‖ ^ (kf u a : ℕ) := by
      intro l hl
      have := hspec l hl
      simp only [sign_form, Nf, exp_mul_log_eq_pow _ moller_character_formula] at this
      exact this
    have box_extension_bound := h_zero_set _ (h_min_image_exists_2 u)
    have h_norm_bound_35 : ‖u - Z_satisfies_relation u‖ ≤ ρ / 2 := by nlinarith
    refine ⟨taylor_approximation_error_bound_abc_counting_estimates (c a) (P a) μ κ ρ L η (Z_satisfies_relation u) u (kf u a) hρ hη complexification_tensor_lift_2 hLμ moller_character_formula h_norm_bound_35 h_cond_4 hκ
      (fun α hP => rank_bound_on_ball a α hP (Z_satisfies_relation u) box_extension_bound)
      (fun α hP => house_zero_eq_zero_house_function_and_theta_polynomials a α hP u (h_ball_subset_3 (h_ball_subset_5 hu))) hdom, ?_⟩
    obtain ⟨α, hP⟩ := h_exists_alpha a
    obtain ⟨-, -, p_adic_prime_nonzero, h_last_bound_4, h_measure_bound, -⟩ := rank_bound_on_ball a α hP (Z_satisfies_relation u) box_extension_bound
    have valuation_subring_integral : 0 < ‖conditional_truncation (c a) (P a) p_adic_prime_nonzero (Z_satisfies_relation u)‖ := by
      refine norm_pos_iff.2 fun h => h_measure_bound ?_
      rw [← conditional_truncation_pos (c a) (P a) p_adic_prime_nonzero (Z_satisfies_relation u) α hP, h]
      rfl
    by_cases hlk : (⟨p_adic_prime_nonzero, Nat.lt_succ_of_le h_last_bound_4⟩ : Fin (μ + 1)) = kf u a
    · rw [← hlk]
      exact valuation_subring_integral
    · have h2 := hdom _ hlk
      simp only at h2
      have h1 : 0 < L * ‖conditional_truncation (c a) (P a) p_adic_prime_nonzero (Z_satisfies_relation u)‖ * ‖u - Z_satisfies_relation u‖ ^ p_adic_prime_nonzero := by positivity
      by_contra hT
      have : ‖conditional_truncation (c a) (P a) (kf u a) (Z_satisfies_relation u)‖ = 0 := le_antisymm (not_lt.1 hT) (norm_nonneg _)
      rw [this, zero_mul] at h2
      linarith
  have cF : auxiliary_structure_for_height_bound c r η Flat (polynomial_closure * power_bound_property * 1) := by
    refine fiber_product_bound_abc_counting_estimates c r η Flat (fun u => (Z_satisfies_relation u, kf u)) (dedekind_zeta_nonvanishing ×ˢ Finset.univ) _ 1
      (fun u _ => Finset.mem_product.2 ⟨h_min_image_exists_2 u, Finset.mem_univ _⟩) ?_ zero_le_one ?_
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul]
      apply mul_le_mul card_le_closure _ (by positivity) (by linarith)
      rw [hKc]
      push_cast
      exact pow_le_pow_right₀ (by linarith) hp
    rintro ⟨ζ, k⟩ _
    apply base_case_bound_one
    rcases Set.eq_empty_or_nonempty {u | u ∈ Flat ∧ (Z_satisfies_relation u, kf u) = (ζ, k)} with he | ⟨u1, hu1, h_flat_nonempty⟩
    · right
      rw [he]
      exact Set.subsingleton_empty
    left
    simp only [Prod.mk.injEq] at h_flat_nonempty
    let T : ∀ a, J a → ℂ := fun a => conditional_truncation (c a) (P a) (k a) ζ
    have h_t_pos_2 : ∀ a, 0 < ‖T a‖ := by
      intro a
      have := (homogeneous_lift_valuation_coefficient_matrix_encoding u1 hu1 a).2
      rw [h_flat_nonempty.1, h_flat_nonempty.2] at this
      exact this
    refine ⟨fun _ => 0, fun a _ => ((‖T a‖ : ℂ))⁻¹ • T a, fun u _ => by simpa using hr.le,
      fun a => differentiableOn_const _, ?_, ?_, ?_⟩
    · intro a q _
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_t_pos_2 a),
        inv_mul_cancel₀ (h_t_pos_2 a).ne']
      norm_num
    · intro a
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h_t_pos_2 a),
        inv_mul_cancel₀ (h_t_pos_2 a).ne']
    · rintro u ⟨huF, huf⟩ a
      simp only [Prod.mk.injEq] at huf
      have hf := (homogeneous_lift_valuation_coefficient_matrix_encoding u huF a).1
      rw [huf.1, huf.2] at hf
      obtain ⟨moller_character_formula, -⟩ := iterated_deriv_eq u huF.1 huF.2.1
      rw [huf.1] at moller_character_formula
      have hw : (u - ζ) ^ (k a : ℕ) ≠ 0 := pow_ne_zero _ (norm_pos_iff.1 moller_character_formula)
      have hn : ((‖T a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (h_t_pos_2 a).ne'
      refine ⟨((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹, ?_⟩
      have e : ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • c a u - ((‖T a‖ : ℂ))⁻¹ • T a =
          ((u - ζ) ^ (k a : ℕ) * (‖T a‖ : ℂ))⁻¹ • (c a u - (u - ζ) ^ (k a : ℕ) • T a) := by
        rw [smul_sub, smul_smul]
        congr 2
        field_simp
      rw [e, norm_smul, norm_inv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (h_t_pos_2 a)]
      have hpos : 0 < ‖u - ζ‖ ^ (k a : ℕ) * ‖T a‖ := mul_pos (pow_pos moller_character_formula _) (h_t_pos_2 a)
      rw [inv_mul_le_iff₀ hpos]
      calc _ ≤ η * (‖T a‖ * ‖u - ζ‖ ^ (k a : ℕ)) := hf
        _ = _ := by ring
  have h_log_two_nonneg : 0 < Real.log 2 := Real.log_pos (by norm_num)
  choose exists_commute center_eq_comap using fun (ζ : ℂ) (a : ι) =>
    exponential_sum_gap_holds (Fin (μ + 1)) (sign_form ζ a) Nf L (fun i => norm_nonneg _) nf_exists (by linarith)
  obtain ⟨combined_index_type_admissible_pair_data_bundle, hI0, floor_range_bound⟩ := floor_finite_range (Real.log 2) (Real.log (η * ρ / (4 * κ)))
    (Real.log (θ * ρ / 2)) h_log_two_nonneg
  choose family_sets h_card_bound_12 h_choose using fun (ζ : ℂ) (x : ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) =>
    floor_finite_range (Real.log 2) (exists_commute ζ x.1 x.2 - Real.log L) (exists_commute ζ x.1 x.2 + Real.log L) h_log_two_nonneg
  let zeta_admissible_set : ℂ → Finset ℤ := fun ζ => combined_index_type_admissible_pair_data_bundle ∪ Finset.univ.biUnion (family_sets ζ)
  have h_card_bound_5 : ∀ ζ, ((zeta_admissible_set ζ).card : ℝ) ≤ transfer_data_structure_weight_decomposition_proximity * X := by
    intro ζ
    have hA := log_ratio_bound_abc_counting_estimates θ κ ρ η hκ hθ h_theta_le_bound hρ hη hX
    have hB : ∀ x, ((family_sets ζ x).card : ℝ) ≤ (8 * μ + 14) * X := fun x =>
      (h_card_bound_12 ζ x).trans (log_sum_bound_abc_counting_estimates μ η L _ hη complexification_tensor_lift_2 hL hX)
    have h := card_union_bounding combined_index_type_admissible_pair_data_bundle (family_sets ζ) (4 * X) ((8 * μ + 14) * X) (by linarith [hI0, hA]) hB
    have hcard : ((Fintype.card (ι × Fin (Fintype.card (Fin (μ + 1)) ^ 2)) : ℕ) : ℝ) ≤
        (p : ℝ) * ((μ : ℝ) + 1) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
    have z_sub_x_ne_zero : 0 ≤ (8 * (μ : ℝ) + 14) * X := by positivity
    have h_sub_ne_zero := mul_le_mul_of_nonneg_right hcard z_sub_x_ne_zero
    show ((combined_index_type_admissible_pair_data_bundle ∪ Finset.univ.biUnion (family_sets ζ)).card : ℝ) ≤ transfer_data_structure_weight_decomposition_proximity * X
    rw [hBc]
    nlinarith
  let element_of_S_j : ℂ → ℂ × ℤ := fun u => (Z_satisfies_relation u, ⌊Real.log ‖u - Z_satisfies_relation u‖ / Real.log 2⌋)
  have cS : auxiliary_structure_for_height_bound c r η Shell (polynomial_closure * (transfer_data_structure_weight_decomposition_proximity * X) * (100 / sig μ ^ 2 * galois_root_adjoin)) := by
    refine fiber_product_bound_abc_counting_estimates c r η Shell element_of_S_j (dedekind_zeta_nonvanishing.biUnion fun ζ => (zeta_admissible_set ζ).image fun n => (ζ, n)) _ _ ?_ ?_
      (by positivity) ?_
    · rintro u ⟨hu, one_point_weighted_sum_probabilistic_independence_bounds, hnot⟩
      obtain ⟨moller_character_formula, h_log_bound_33⟩ := iterated_deriv_eq u hu one_point_weighted_sum_probabilistic_independence_bounds
      refine Finset.mem_biUnion.2 ⟨Z_satisfies_relation u, h_min_image_exists_2 u, Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
      by_cases hA : 4 * κ * ‖u - Z_satisfies_relation u‖ ≤ η * ρ
      · have hG : ¬ hypothesis_structure_nonzero_weights u := fun hG => hnot ⟨hA, hG⟩
        simp only [hypothesis_structure_nonzero_weights, not_forall] at hG
        obtain ⟨a, ha⟩ := hG
        obtain ⟨j, hj⟩ := center_eq_comap (Z_satisfies_relation u) a _ ha
        rw [abs_lt] at hj
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, j), Finset.mem_univ _,
          h_choose (Z_satisfies_relation u) (a, j) _ (by linarith) (by linarith)⟩)
      · replace hA := not_le.1 hA
        have h_nonneg_expression : 0 < κ := by linarith
        refine Finset.mem_union_left _ (floor_range_bound _ ?_ ?_)
        · apply Real.log_le_log (by positivity)
          rw [div_le_iff₀ (by positivity)]
          linarith
        · exact Real.log_le_log moller_character_formula h_log_bound_33.le
    · have h1 : (dedekind_zeta_nonvanishing.biUnion fun ζ => (zeta_admissible_set ζ).image fun n => (ζ, n)).card ≤
          ∑ ζ ∈ dedekind_zeta_nonvanishing, (zeta_admissible_set ζ).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ζ _ => Finset.card_image_le)
      have h2 : ((dedekind_zeta_nonvanishing.biUnion fun ζ => (zeta_admissible_set ζ).image fun n => (ζ, n)).card : ℝ) ≤
          ∑ ζ ∈ dedekind_zeta_nonvanishing, ((zeta_admissible_set ζ).card : ℝ) := by exact_mod_cast h1
      refine h2.trans ((Finset.sum_le_sum fun ζ _ => h_card_bound_5 ζ).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card_le_closure (by positivity)
    · rintro ⟨ζ, ν⟩ _
      refine counting_estimate_complex c P μ κ ρ r η (Real.exp (ν * Real.log 2)) obtain_laurent ζ dedekind_zeta_nonvanishing Z_satisfies_relation _ hρ hθ theta_kappa_eq_one hr
        h_r_le_r_pow4 hη (Real.exp_pos _) rank_bound_on_ball house_zero_eq_zero_house_function_and_theta_polynomials h_exists_alpha h_finite_zero_set_2 h_min_image_4 ?_
      rintro u ⟨⟨hu, one_point_weighted_sum_probabilistic_independence_bounds, -⟩, huf⟩
      simp only [element_of_S_j, Prod.mk.injEq] at huf
      obtain ⟨moller_character_formula, h_log_bound_33⟩ := iterated_deriv_eq u hu one_point_weighted_sum_probabilistic_independence_bounds
      have h1 := Int.floor_le (Real.log ‖u - Z_satisfies_relation u‖ / Real.log 2)
      have h2 := Int.lt_floor_add_one (Real.log ‖u - Z_satisfies_relation u‖ / Real.log 2)
      rw [huf.2] at h1 h2
      rw [huf.1] at h1 h2 moller_character_formula h_log_bound_33
      rw [le_div_iff₀ h_log_two_nonneg] at h1
      rw [div_lt_iff₀ h_log_two_nonneg] at h2
      refine ⟨hu, huf.1, ?_, ?_, h_log_bound_33⟩
      · calc Real.exp (ν * Real.log 2) ≤ Real.exp (Real.log ‖u - ζ‖) := Real.exp_le_exp.2 h1
          _ = ‖u - ζ‖ := Real.exp_log moller_character_formula
      · calc ‖u - ζ‖ = Real.exp (Real.log ‖u - ζ‖) := (Real.exp_log moller_character_formula).symm
          _ < Real.exp (ν * Real.log 2 + Real.log 2) := Real.exp_lt_exp.2 (by linarith)
          _ = 2 * Real.exp (ν * Real.log 2) := by
              rw [Real.exp_add, Real.exp_log (by norm_num)]
              ring
  have cubic_diophantine_bound_for_helper_fn := union_additive_bound c r η (union_additive_bound c r η nat_matrix_to_int cF) cS
  refine subset_monotone_bound c r η cubic_diophantine_bound_for_helper_fn hcov ?_
  have galois_root_ge_one : 1 ≤ galois_root_adjoin * X := by nlinarith
  have e1 : polynomial_closure + polynomial_closure * power_bound_property * 1 + polynomial_closure * (transfer_data_structure_weight_decomposition_proximity * X) * (100 / sig μ ^ 2 * galois_root_adjoin) =
      polynomial_closure * (1 + power_bound_property) + polynomial_closure * transfer_data_structure_weight_decomposition_proximity * Q_nonneg_diagonal * (galois_root_adjoin * X) := by
    rw [h_log_height_nonneg_2]
    ring
  rw [e1]
  have h1 : polynomial_closure * (1 + power_bound_property) ≤ polynomial_closure * (1 + power_bound_property) * (galois_root_adjoin * X) :=
    le_mul_of_one_le_right (by positivity) galois_root_ge_one
  calc _ ≤ polynomial_closure * (1 + power_bound_property) * (galois_root_adjoin * X) + polynomial_closure * transfer_data_structure_weight_decomposition_proximity * Q_nonneg_diagonal * (galois_root_adjoin * X) := by linarith
    _ = polynomial_closure * (1 + power_bound_property + transfer_data_structure_weight_decomposition_proximity * Q_nonneg_diagonal) * galois_root_adjoin * X := by ring

end abc_analytic_foundation.A.abc_counting_estimates

namespace abc_analytic_foundation.A

open Metric abc_analytic_foundation.A.abc_counting_estimates

theorem uniform_covering_bound_finite_family_holds : abc_analytic_foundation.A.height_bound_thue_siegel := by
  intro μ κ m p
  by_cases hκ : 1 ≤ κ
  · exact analytic_coefficient_bound_abc_counting_estimates μ κ m p hκ
  refine ⟨1, ?_⟩
  intro ι _ J _ c obtain_laurent ρ r η hp hm hρ h_p_divides hnz hr h_r_le_r_pow4 hη h_extra_58
  have hX := log_one_over_eta_ge_one hη h_extra_58
  have hR := inverse_square_ge_sixteen hr h_r_le_r_pow4
  by_cases hθ : 0 < scaled_length μ κ
  · have hι : IsEmpty ι := ⟨fun a => by
      obtain ⟨α, z, hz, hc⟩ := hnz a
      rcases h_p_divides a α with h | h
      · exact hc (h z hz)
      · exact hκ (h obtain_laurent (mem_ball_self (mul_pos hθ hρ))).1⟩
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : combinatorial_data_structure c r η (ball obtain_laurent (scaled_length μ κ * ρ / 2)) :=
      ⟨fun _ => 0, fun a => isEmptyElim a, fun u _ => by simpa using hr.le,
        fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
        fun u _ a => isEmptyElim a⟩
    refine subset_monotone_bound c r η (base_case_bound_one c r η (Or.inl nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation)) le_rfl ?_
    nlinarith
  · have he : ball obtain_laurent (scaled_length μ κ * ρ / 2) = ∅ := by
      rw [Metric.ball_eq_empty]
      have h_theta_4 := not_lt.1 hθ
      nlinarith
    rw [he]
    refine subset_monotone_bound c r η (empty_base_abc_analytic_foundation c r η) le_rfl ?_
    exact mul_nonneg (by positivity) (by linarith)

end abc_analytic_foundation.A
