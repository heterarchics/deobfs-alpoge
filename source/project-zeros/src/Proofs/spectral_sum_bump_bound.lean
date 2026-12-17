module

public import Proofs.bump_function_integral_bound
public import Proofs.bump_function_integral_bounds
public import Proofs.approximation_error_bounds_5

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

set_option maxHeartbeats 800000 in
theorem spectral_sum_inequality_bump_function_integral_bounds {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 C1 δ γ : ℝ} {ψ : G → ℂ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hη : 0 < η) (h_vanishing : η ≤ β) (h_beta_bound_11 : β ≤ 1 / 16) (h_four_beta_le_delta : 4 * β ≤ Δ)
    (abs_disc_ge_one : Δ ≤ 1 / 4) (hε : 0 < ε) (h_eps_lt : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hu0 : 1 ≤ 2 * ε * T) (obtain_hyp : 4 * Real.log (1 / ε + 1) ≤ T)
    (h_orthogonality_4 : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (h_phi_prop_2 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (h_max_ideal_prop : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    {r : ℕ} (hr : (r : ℝ) * Δ + Δ ≤ T) (τ : G)
    (h_floor_le : ∀ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊) :
    (∀ s : ℕ, 0 ≤ ratio_of_integrals φ η β ε T Δ γ ψ τ r * scaling_constant ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) ∧
      ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, ratio_of_integrals φ η β ε T Δ γ ψ τ r * scaling_constant ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) ≤ 1 ∧
      ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, ratio_of_integrals φ η β ε T Δ γ ψ τ r * scaling_constant ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
          ((step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
              (C1 * Real.log (step_count_bound_bump_function_integral_bounds ε T Δ r) + δ * T) +
            weighted_integral_sum_spectral_character_approximation T (single_element_indicator_function_bump_function_integral_bounds η φ τ (step_count_bound_bump_function_integral_bounds ε T Δ r) s) *
              top_val T (single_element_indicator_function_bump_function_integral_bounds η φ τ (step_count_bound_bump_function_integral_bounds ε T Δ r) s) / Fintype.card G) ≤
        scaling_constant ε T Δ c1 ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
          ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
            ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
          (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by
  classical
  have beta_ne_zero : 0 < β := lt_of_lt_of_le hη h_vanishing
  have hΔ : 0 < Δ := by linarith
  have valuation_subring_integral : 0 < T := by nlinarith
  have hr0 : (0 : ℝ) ≤ r * Δ := by positivity
  have two_r_t_eq_rho : (r : ℝ) * Δ ≤ T := by linarith
  obtain ⟨hn1, hn2, kernel_nonzero_2, h_n_ge_nine, nonvanishing_log_representation, h_sum_estimate, h_pos_zero_two, h_step_bound_2⟩ :=
    bounds_and_sum_estimate (φ := φ) (c1 := c1) hη h_vanishing h_beta_bound_11 hε h_eps_lt hc1 hΔ hu0 obtain_hyp h_orthogonality_4 h_max_ideal_prop two_r_t_eq_rho τ
  have psi_zero_eq : ∀ k, 0 ≤ phi_eval_at_threshold φ ε T Δ τ r k := fun k => (h_orthogonality_4 _ _ _ _).1
  have psi_lt_bound : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → phi_eval_at_threshold φ ε T Δ τ r k = 0 :=
    fun k hk => h_phi_prop_2 _ _ _ _ hk
  obtain ⟨monic_proof, h_bounded_poly, h_total_degree, h_decomp_cond, h_log_height_eq_2, tag_delta_bound, h_integral_bound, h_extra_40⟩ :=
    bump_function_properties_bump_function_integral_bounds (a := (r : ℝ) * Δ) hη h_vanishing h_four_beta_le_delta (by linarith) hr0 psi_zero_eq psi_lt_bound
  obtain ⟨htm, product_valuation_bound_relation_valuation_construction, -, -⟩ := target_function_properties hψ (γ := γ) (u0 := 2 * ε * T) (by linarith) valuation_subring_integral.le τ
  have h_exp_half_delta : Real.exp (Δ / 2) ≤ 73 / 64 := by
    have h1 : |Δ / 2| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := le_abs_self (Real.exp (Δ / 2) - 1 - Δ / 2)
    nlinarith
  set n : ℝ := (step_count_bound_bump_function_integral_bounds ε T Δ r : ℝ) with hn
  set tag_of := partial_sum_up_to_beta η β (phi_eval_at_threshold φ ε T Δ τ r) with h_tag_def
  set N := scaling_constant ε T Δ c1 with card_def_x
  set b := 2 * ε * T / (2 * ε * T + r * Δ) with b_def_3
  set I := ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, weighted_exp_sum_over_grid η β ((r : ℝ) * Δ) Δ
    (phi_eval_at_threshold φ ε T Δ τ r) u with eq_i_def
  set W := ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u with h_span
  have corollary_Q : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [b_def_3, div_le_one (by positivity)]; linarith
  have quadratic_form_real_part_nonnegativity : 0 < n := lt_of_lt_of_le (Real.exp_pos _) kernel_nonzero_2
  have n1_bound : 1 ≤ n := le_trans (Real.one_le_exp (by positivity)) kernel_nonzero_2
  have valuation_bound_submodule_2 : 0 < N := by rw [card_def_x]; unfold scaling_constant; positivity
  have abs_norm_pos : 0 < I := lt_of_lt_of_le (by positivity) tag_delta_bound
  have h_w_nonneg_2 : 0 ≤ W := intervalIntegral.integral_nonneg (by nlinarith) (fun u _ => (product_valuation_bound_relation_valuation_construction u).1)
  have hW : W ≤ 2 * b * Δ := by
    have hI : IntervalIntegrable (target γ ψ (2 * ε * T) T τ) MeasureTheory.volume
        ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) := by
      refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun htm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun u => ?_
      show ‖target γ ψ (2 * ε * T) T τ u‖ ≤ ‖(2 : ℝ)‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (product_valuation_bound_relation_valuation_construction u).1]
      have h1 := (product_valuation_bound_relation_valuation_construction u).2
      have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      norm_num; linarith
    calc W ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * b := by
          refine intervalIntegral.integral_mono_on (by nlinarith) hI intervalIntegrable_const ?_
          intro u hu
          refine (product_valuation_bound_relation_valuation_construction u).2.trans ?_
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ b :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          linarith
      _ = 2 * b * Δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcc : ratio_of_integrals φ η β ε T Δ γ ψ τ r = W / I := rfl
  set cc := ratio_of_integrals φ η β ε T Δ γ ψ τ r with h_cc_def
  have h_const_rank : 0 ≤ cc := by rw [hcc]; exact div_nonneg h_w_nonneg_2 abs_norm_pos.le
  have cc_tag_bound : cc * tag_of ≤ 16 * b := by
    have h1 : tag_of * Δ ≤ 8 * I := by linarith [tag_delta_bound]
    have h2 : cc * (tag_of * Δ) ≤ cc * (8 * I) := mul_le_mul_of_nonneg_left h1 h_const_rank
    have h3 : cc * (8 * I) = 8 * W := by rw [hcc]; field_simp
    have h4 : cc * tag_of * Δ ≤ 16 * b * Δ := by linarith [h2, h3, hW]
    exact le_of_mul_le_mul_right h4 hΔ
  have h_cc_n_c1_bound : cc * n * c1 ≤ 16 * b * η := by
    have h1 : cc * (c1 * n) ≤ cc * (η * tag_of) := mul_le_mul_of_nonneg_left h_pos_zero_two h_const_rank
    have h2 : cc * (η * tag_of) = η * (cc * tag_of) := by ring
    have h3 : η * (cc * tag_of) ≤ η * (16 * b) := mul_le_mul_of_nonneg_left cc_tag_bound hη.le
    linarith
  have hw0 : ∀ s : ℕ, 0 ≤ cc * N * Real.exp ((s : ℝ) * η / 2) := fun s =>
    mul_nonneg (mul_nonneg h_const_rank valuation_bound_submodule_2.le) (Real.exp_pos _).le
  have hsS : ∀ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, (r : ℝ) * Δ ≤ (s : ℝ) * η := by
    intro s hs
    unfold finset_grid_indices at hs
    exact (Finset.mem_filter.1 hs).2.1
  have exp_identity : N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) =
      c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε) * Real.exp (Δ / 2) /
        (40 * b * η) := by
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add, card_def_x]
    unfold scaling_constant
    field_simp
  have b_le_sum_weights : ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) ≤ 1 := by
    rw [← Finset.mul_sum]
    calc cc * N * ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2)
        ≤ cc * N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) :=
          mul_le_mul_of_nonneg_left h_extra_40 (mul_nonneg h_const_rank valuation_bound_submodule_2.le)
      _ = cc * (c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε)) *
            Real.exp (Δ / 2) / (40 * b * η) := by rw [mul_assoc cc N, exp_identity]; ring
      _ ≤ cc * (c1 * n) * Real.exp (Δ / 2) / (40 * b * η) := by
          gcongr
      _ ≤ 16 * b * η * Real.exp (Δ / 2) / (40 * b * η) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [h_cc_n_c1_bound]) (Real.exp_pos _).le
      _ = 2 / 5 * Real.exp (Δ / 2) := by field_simp; ring
      _ ≤ 1 := by linarith
  refine ⟨hw0, b_le_sum_weights, ?_⟩
  have h_log_two_nonneg : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have h_log_height_nonneg_4 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 := by
    have h1 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      mul_nonneg (abs_nonneg _) (by positivity)
    have h2 : 0 ≤ δ * T := mul_nonneg hδ valuation_subring_integral.le
    linarith
  set X := |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 with h_ratio_quantity_eq
  have h_log_nonneg_60 : 0 ≤ Real.log n := Real.log_nonneg n1_bound
  have log_height_bound : ∀ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ,
      n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          weighted_integral_sum_spectral_character_approximation T (single_element_indicator_function_bump_function_integral_bounds η φ τ (step_count_bound_bump_function_integral_bounds ε T Δ r) s) *
            top_val T (single_element_indicator_function_bump_function_integral_bounds η φ τ (step_count_bound_bump_function_integral_bounds ε T Δ r) s) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) * X := by
    intro s hs
    obtain ⟨hcs, finsum_nonneg_2, hci, h_ring_coeff_poly⟩ := support_and_integral_bounds_for_step hη hr0 psi_zero_eq psi_lt_bound hs (T := T) (by linarith)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ τ' u, single_element_indicator_function_bump_function_integral_bounds η φ τ (step_count_bound_bump_function_integral_bounds ε T Δ r) s τ' u =
        if τ = τ' then stepped_function_value η (phi_eval_at_threshold φ ε T Δ τ r) s u else 0 := by
      intro τ' u
      unfold single_element_indicator_function_bump_function_integral_bounds
      by_cases h : τ = τ'
      · subst h
        rw [if_pos rfl, if_pos rfl, h_floor_le s hs]
        rfl
      · rw [if_neg h, if_neg h]
    have h_e_le_m : weighted_integral_sum_spectral_character_approximation T (single_element_indicator_function_bump_function_integral_bounds η φ τ (step_count_bound_bump_function_integral_bounds ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, stepped_function_value η (phi_eval_at_threshold φ ε T Δ τ r) s u * Real.exp (-u) := by
      unfold weighted_integral_sum_spectral_character_approximation
      simp_rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    have bounded_lie_approx : top_val T (single_element_indicator_function_bump_function_integral_bounds η φ τ (step_count_bound_bump_function_integral_bounds ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, stepped_function_value η (phi_eval_at_threshold φ ε T Δ τ r) s u := by
      unfold top_val
      simp_rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    rw [h_e_le_m, bounded_lie_approx]
    have h_nonzero_elem : 0 ≤ ∫ u in (0 : ℝ)..T, stepped_function_value η (phi_eval_at_threshold φ ε T Δ τ r) s u :=
      intervalIntegral.integral_nonneg valuation_subring_integral.le (fun u _ => finsum_nonneg_2 u)
    have integral_nonneg_2 : 0 ≤ ∫ u in (0 : ℝ)..T, stepped_function_value η (phi_eval_at_threshold φ ε T Δ τ r) s u * Real.exp (-u) :=
      intervalIntegral.integral_nonneg valuation_subring_integral.le (fun u _ => mul_nonneg (finsum_nonneg_2 u) (Real.exp_pos _).le)
    have h_last_bound_3 : 0 ≤ η * tag_of := by positivity
    have transcendence_linear_dependence_from_unique_derivation : 0 < Real.exp (-((s : ℝ) * η)) := Real.exp_pos _
    have hdiag : (∫ u in (0 : ℝ)..T, stepped_function_value η (phi_eval_at_threshold φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, stepped_function_value η (phi_eval_at_threshold φ ε T Δ τ r) s u) ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) := by
      calc _ ≤ (Real.exp (-((s : ℝ) * η)) * (η * tag_of)) * (η * tag_of) :=
            mul_le_mul h_ring_coeff_poly hci h_nonzero_elem (by positivity)
        _ = Real.exp (-((s : ℝ) * η)) * (η * tag_of) ^ 2 := by ring
        _ ≤ Real.exp (-((s : ℝ) * η)) * n ^ 2 := by
            gcongr
        _ = _ := by ring
    have h_card_eq_degree : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h_diag_im_bound : (∫ u in (0 : ℝ)..T, stepped_function_value η (phi_eval_at_threshold φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, stepped_function_value η (phi_eval_at_threshold φ ε T Δ τ r) s u) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) :=
      (div_le_self (mul_nonneg integral_nonneg_2 h_nonzero_elem) h_card_eq_degree).trans hdiag
    have h_sum_bound_3 : C1 * Real.log n ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C1) h_log_nonneg_60).trans
        (mul_le_mul_of_nonneg_left nonvanishing_log_representation (abs_nonneg _))
    have hne2 : 0 ≤ n ^ 2 * Real.exp (-((s : ℝ) * η)) := by positivity
    have := mul_le_mul_of_nonneg_left (show C1 * Real.log n + δ * T ≤
      |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T by linarith) hne2
    have exp_nilpotent_intertiner : n ^ 2 * Real.exp (-((s : ℝ) * η)) * X = n ^ 2 * Real.exp (-((s : ℝ) * η)) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T) +
          n ^ 2 * Real.exp (-((s : ℝ) * η)) := by rw [h_ratio_quantity_eq]; ring
    linarith [this, h_diag_im_bound, exp_nilpotent_intertiner]
  have imag_lower_bound : ((finset_grid_indices η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
      ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun s hs =>
      Real.exp_le_exp.2 (by linarith [hsS s hs])
  have hcard : ((finset_grid_indices η β ((r : ℝ) * Δ) Δ).card : ℝ) ≤ Δ / η * Real.exp (Δ / 2) := by
    have h1 := imag_lower_bound.trans h_extra_40
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add] at h1
    have h2 : 0 < Real.exp ((r : ℝ) * Δ / 2) := Real.exp_pos _
    have h3 : ((finset_grid_indices η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
        (Δ / η * Real.exp (Δ / 2)) * Real.exp ((r : ℝ) * Δ / 2) := by linarith
    exact le_of_mul_le_mul_right h3 h2
  have h_sum_exp : ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) ≤
      Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    calc _ ≤ (finset_grid_indices η β ((r : ℝ) * Δ) Δ).card • Real.exp (-((r : ℝ) * Δ / 2)) :=
          Finset.sum_le_card_nsmul _ _ _ fun s hs => Real.exp_le_exp.2 (by linarith [hsS s hs])
      _ = ((finset_grid_indices η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp (-((r : ℝ) * Δ / 2)) :=
          nsmul_eq_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have implies_euclidean_plane : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
      Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)) := by
    have h1 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
        b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
          Real.exp (-((r : ℝ) * Δ / 2)) := by gcongr
    have h2 : Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
        Real.exp (-((r : ℝ) * Δ / 2)) = Real.exp (ε * T) * b ^ 2 / ε *
          (Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) +
            b * Real.exp (-((r : ℝ) * Δ / 2)) := by ring
    rw [h3, h2, mul_one] at h1
    have h4 : b * Real.exp (-((r : ℝ) * Δ / 2)) ≤ Real.exp (-((r : ℝ) * Δ / 2)) := by
      have := Real.exp_pos (-((r : ℝ) * Δ / 2))
      nlinarith
    linarith
  have exp_decay_identity : N * Δ / c1 * (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) =
      N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) := by
    rw [Real.exp_neg (ε * T), card_def_x]
    unfold scaling_constant
    field_simp
  have cc_n_upper_bound : cc * n ≤ 16 * b * η / c1 := by rw [le_div_iff₀ hc1]; linarith [h_cc_n_c1_bound]
  have h_log_height_nonneg_2 : 0 ≤ N * n * X * (Δ / η) * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    positivity
  have algebra_map_eq_c : cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) ≤
      N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
    calc cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)))
        = (cc * n) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := by ring
      _ ≤ (16 * b * η / c1) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := mul_le_mul_of_nonneg_right cc_n_upper_bound h_log_height_nonneg_2
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) * (b * n * Real.exp (-((r : ℝ) * Δ / 2))) := by
          field_simp
      _ ≤ 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) := by
          gcongr
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1 *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)))) := by ring
      _ = 16 * Real.exp (Δ / 2) * X * (N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2)))) := by rw [exp_decay_identity]
      _ = (640 * Real.exp (Δ / 2)) * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by ring
      _ ≤ 730 * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
          gcongr
          linarith
      _ = _ := by ring
  calc ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
        (n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          weighted_integral_sum_spectral_character_approximation T (single_element_indicator_function_bump_function_integral_bounds η φ τ (step_count_bound_bump_function_integral_bounds ε T Δ r) s) *
            top_val T (single_element_indicator_function_bump_function_integral_bounds η φ τ (step_count_bound_bump_function_integral_bounds ε T Δ r) s) / Fintype.card G)
      ≤ ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
          (n ^ 2 * Real.exp (-((s : ℝ) * η)) * X) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (log_height_bound s hs) (hw0 s)
    _ = cc * N * (n ^ 2 * X) * ∑ s ∈ finset_grid_indices η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h : Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η)) =
            Real.exp (-((s : ℝ) * η / 2)) := by rw [← Real.exp_add]; ring_nf
        calc _ = cc * N * (n ^ 2 * X) * (Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η))) := by
              ring
          _ = _ := by rw [h]
    _ ≤ cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) :=
        mul_le_mul_of_nonneg_left h_sum_exp (by positivity)
    _ ≤ _ := algebra_map_eq_c

end spectral_character_approximation.bump_function_integral_bounds
