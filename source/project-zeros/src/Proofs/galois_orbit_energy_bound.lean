module

public import Proofs.log_integral_indicator_bounds
public import Proofs.log_transform_integrability

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace spectral_character_approximation.log_integral_indicator_bounds

open main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bound_by_measure (E : main_structure_spectral_character_approximation L) {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (ha : 0 < a₀) (hnn : ∀ k τ u, 0 ≤ S k τ u) (logHeight_nat_bound : ∀ k τ u, ∃ m : ℕ, S k τ u = m)
    (h_sum_bound_11 : ∀ τ u, ∑ k, S k τ u ≤ n)
    (hsupp : ∀ k τ u, S k τ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁))
    (energy_set_pos : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
      ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u')
    (m : ℕ) :
    ∑ k, energy_form m (fun τ => dyadic_indicator a₀ (S k τ)) (E.mk_word (floor_of_sinf_over_image E a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.alg_closure_zmod_p_unitary_approximation_setup * E.g.η + J * (E.eta_times_n1_minus_one + 2 * E.g.η)) := by
  classical
  choose s hs quadratic_form_bound_by_rank using energy_set_pos
  have hβ := E.g.beta_pos_x
  have hη := E.g.h_eta_pos_4
  have h_eta_times_n1 : 0 ≤ E.eta_times_n1_minus_one := mul_nonneg (by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.h_n1_lower_bound
    linarith) hη.le
  have hpos : ∀ j, 0 < E.exponential_threshold_diophantine_approximation_main_10 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hAs : ∀ k τ d μ, (dyadic_indicator a₀ (S k τ) d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup := by
    intro k τ d μ kernel_nonzero_2
    have hμ : 0 < μ := by
      by_contra hle
      apply kernel_nonzero_2
      unfold dyadic_indicator
      rw [if_neg (fun h' => hle h'.1)]
      simp
    rw [eval_indicator_log_formula hμ] at kernel_nonzero_2
    have hS : S k τ (Real.log (a₀ / μ)) ≠ 0 := by
      intro h0
      apply kernel_nonzero_2
      rw [h0, if_neg (not_lt.2 (Nat.cast_nonneg d))]
    obtain ⟨h1, h2⟩ := hsupp k τ _ hS
    have mu_exp_bound : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
      field_simp
    rw [mu_exp_bound] at h1 h2
    exact ⟨h1, h2.trans (log_integral_indicator_bounds.sequence_E_monotone E (Nat.sub_le _ _))⟩
  have hBs : ∀ k τ d μ, (E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup := by
    intro k τ d μ kernel_nonzero_2
    by_cases hμ : ∃ j < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j
    · obtain ⟨j, hj, log_height_bound_2⟩ := hμ
      exact log_integral_indicator_bounds.interval_subset_bounded_range E hj log_height_bound_2
    · push_neg at hμ
      exact absurd (log_integral_indicator_bounds.eval_zero_outside_all_blocks E _ τ d hμ) kernel_nonzero_2
  have coeff_bilinear_bound : ∀ k τ d μ, 0 ≤ (dyadic_indicator a₀ (S k τ) d μ : ℝ) ∧ (dyadic_indicator a₀ (S k τ) d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    unfold dyadic_indicator
    split_ifs <;> simp
  have zero_one_in_off_diag : ∀ k τ d μ, 0 ≤ (E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ : ℝ) ∧
      (E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    by_cases hμ : ∃ j < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j
    · obtain ⟨j, hj, log_height_bound_2⟩ := hμ
      rw [log_integral_indicator_bounds.eval_indicator_formula_in_block E _ τ d hj log_height_bound_2]
      split_ifs <;> norm_num
    · push_neg at hμ
      rw [log_integral_indicator_bounds.eval_zero_outside_all_blocks E _ τ d hμ]
      norm_num
  have habs : ∀ x : ℝ, 0 ≤ x ∧ x ≤ 1 → |x| ≤ 1 := fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  have h_key_result_3 : ∀ k τ d, AEStronglyMeasurable (fun μ => (dyadic_indicator a₀ (S k τ) d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (aesrongly_measurable_composition_log (b := 0) ha (quadratic_form_bound_by_rank τ k)
      (fun x => if (d : ℝ) < x then (1 : ℝ) else 0)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
    simp only [sub_zero]
    rw [eval_indicator_log_formula hμ]
  have b_le_approximation : ∀ k τ d, AEStronglyMeasurable (fun μ => (E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (Measurable.coe_nnreal_real ?_).aestronglyMeasurable
    show Measurable fun μ => ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup,
      (if d < floor_of_sinf_over_image E a₀ (S k) τ j then (E.union_of_sets_for_block j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hd : d < floor_of_sinf_over_image E a₀ (S k) τ j
    · simp only [hd, if_true]
      exact measurable_one.indicator (log_integral_indicator_bounds.set_measurable_partition_fiber_structure E j)
    · simp only [hd, if_false]
      exact measurable_const
  have h_idempotent_9 : ∀ k τ d, IntegrableOn (fun μ => (dyadic_indicator a₀ (S k τ) d μ : ℝ) * dyadic_indicator a₀ (S k τ) d μ / μ)
      (Set.Ioi 0) := fun k τ d => integrable_product_over_mu_log_integral_indicator_bounds hβ (h_key_result_3 k τ d) (h_key_result_3 k τ d)
        (fun μ => habs _ (coeff_bilinear_bound k τ d μ)) (fun μ => habs _ (coeff_bilinear_bound k τ d μ)) (hAs k τ d)
  have h_place_height : ∀ k τ d, IntegrableOn (fun μ => (E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ : ℝ) *
      E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => integrable_product_over_mu_log_integral_indicator_bounds hβ (b_le_approximation k τ d)
        (b_le_approximation k τ d) (fun μ => habs _ (zero_one_in_off_diag k τ d μ)) (fun μ => habs _ (zero_one_in_off_diag k τ d μ)) (hBs k τ d)
  have hab : ∀ k τ d, IntegrableOn (fun μ => (dyadic_indicator a₀ (S k τ) d μ : ℝ) *
      E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => integrable_product_over_mu_log_integral_indicator_bounds hβ (h_key_result_3 k τ d)
        (b_le_approximation k τ d) (fun μ => habs _ (coeff_bilinear_bound k τ d μ)) (fun μ => habs _ (zero_one_in_off_diag k τ d μ)) (hAs k τ d)
  have iterated_deriv_eq : ∀ k τ d, IntegrableOn (fun μ => ((dyadic_indicator a₀ (S k τ) d μ : ℝ) -
      E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) ^ 2 / μ) (Set.Ioi 0) := by
    intro k τ d
    refine (((h_idempotent_9 k τ d).add (h_place_height k τ d)).sub ((hab k τ d).const_mul 2)).congr (ae_of_all _ fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  set good : (L ≃ₐ[ℚ] L) → Finset ℕ := fun τ => (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun j =>
    ∀ v ∈ s τ, v < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ∨ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) < v) with cone_satisfaction
  set R : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ μ =>
    (n : ℝ) * ((Set.Ioc E.g.β (E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup)).indicator (1 : ℝ → ℝ) μ * 1 / μ) -
      ∑ j ∈ good τ, (n : ℝ) * ((Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator
        (1 : ℝ → ℝ) μ * 1 / μ) with hR
  have h_ev_eq : ∀ τ, IntegrableOn (R τ) (Set.Ioi 0) := fun τ =>
    ((integrable_indicator_over_mu hβ).const_mul _).sub
      (integrable_finset_sum _ fun j _ => (integrable_indicator_over_mu (hpos j)).const_mul _)
  have existence_special_eigenvector : ∀ τ, ∀ μ ∈ Set.Ioi (0 : ℝ), ∑ k, ∑ d ∈ Finset.range m,
      ((dyadic_indicator a₀ (S k τ) d μ : ℝ) - E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) ^ 2 / μ ≤ R τ μ := by
    intro τ μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have key : ∑ k, ∑ d ∈ Finset.range m,
        ((dyadic_indicator a₀ (S k τ) d μ : ℝ) - E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) ^ 2 ≤
        (n : ℝ) * (Set.Ioc E.g.β (E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator
            (1 : ℝ → ℝ) μ := by
      by_cases hg : ∃ j₀ ∈ good τ, μ ∈ E.union_of_sets_for_block j₀
      · obtain ⟨j₀, sieve_bound, log_height_bound_2⟩ := hg
        have h_mem_range : j₀ < E.alg_closure_zmod_p_unitary_approximation_setup := Finset.mem_range.1 (Finset.mem_filter.1 sieve_bound).1
        have boolean_component_weight := (Finset.mem_filter.1 sieve_bound).2
        have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ k d, ((dyadic_indicator a₀ (S k τ) d μ : ℝ) - E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) = 0 := by
          intro k d
          rw [eval_indicator_log_formula hμ0, log_integral_indicator_bounds.eval_indicator_formula_in_block E _ τ d h_mem_range log_height_bound_2]
          have hc := block_sum_eq_f_value (a₀ := a₀) (logHeight_nat_bound k) log_height_bound_2 (log_integral_indicator_bounds.f_constant_on_log_interval E ha (quadratic_form_bound_by_rank τ k) boolean_component_weight log_height_bound_2)
          rw [← hc]
          by_cases hd : d < floor_of_sinf_over_image E a₀ (S k) τ j₀ <;> simp [hd]
        have hL : ∑ k, ∑ d ∈ Finset.range m,
            ((dyadic_indicator a₀ (S k τ) d μ : ℝ) - E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => by rw [house_zero_eq_zero_house_function_and_theta_polynomials k d]; norm_num
        have hmem : μ ∈ Set.Ioc E.g.β (E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup) := log_integral_indicator_bounds.interval_subset_bounded_range E h_mem_range log_height_bound_2
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator
            (1 : ℝ → ℝ) μ = n := by
          rw [Finset.sum_eq_single j₀]
          · rw [← log_integral_indicator_bounds.set_index_unique E, Set.indicator_of_mem log_height_bound_2, Pi.one_apply, mul_one]
          · intro j _ kernel_nonzero_2
            rw [← log_integral_indicator_bounds.set_index_unique E, Set.indicator_apply,
              if_neg (fun h' => kernel_nonzero_2 (log_integral_indicator_bounds.intervals_disjoint E h' log_height_bound_2)), mul_zero]
          · intro h'
            exact absurd sieve_bound h'
        rw [hL, hsum, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, sub_self]
      · push_neg at hg
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator
            (1 : ℝ → ℝ) μ = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [← log_integral_indicator_bounds.set_index_unique E, Set.indicator_apply, if_neg (hg j hj), mul_zero]
        rw [hsum, sub_zero]
        by_cases hmem : μ ∈ Set.Ioc E.g.β (E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup)
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have hle : ∀ k d, ((dyadic_indicator a₀ (S k τ) d μ : ℝ) - E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) ^ 2 ≤
              (dyadic_indicator a₀ (S k τ) d μ : ℝ) := by
            intro k d
            have hBA : (E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ : ℝ) ≤ dyadic_indicator a₀ (S k τ) d μ := by
              by_cases hp : ∃ j < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j
              · obtain ⟨j, hj, log_height_bound_2⟩ := hp
                rw [log_integral_indicator_bounds.eval_indicator_formula_in_block E _ τ d hj log_height_bound_2, eval_indicator_log_formula hμ0]
                have hf := block_sum_bounded_by_f_value (a₀ := a₀) (hnn k) τ log_height_bound_2
                by_cases hd : d < floor_of_sinf_over_image E a₀ (S k) τ j
                · have hd' : (d : ℝ) < S k τ (Real.log (a₀ / μ)) :=
                    lt_of_lt_of_le ((Nat.cast_lt (α := ℝ)).2 hd) hf
                  rw [if_pos hd, if_pos hd']
                · rw [if_neg hd]
                  split_ifs <;> norm_num
              · push_neg at hp
                rw [log_integral_indicator_bounds.eval_zero_outside_all_blocks E _ τ d hp]
                exact (coeff_bilinear_bound k τ d μ).1
            have hA := coeff_bilinear_bound k τ d μ
            have hB := zero_one_in_off_diag k τ d μ
            set A := (dyadic_indicator a₀ (S k τ) d μ : ℝ)
            set B := (E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ : ℝ)
            nlinarith [mul_nonneg (sub_nonneg.2 hBA) (show (0 : ℝ) ≤ 1 - (A - B) by linarith [hA.2, hB.1])]
          calc ∑ k, ∑ d ∈ Finset.range m,
                ((dyadic_indicator a₀ (S k τ) d μ : ℝ) - E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) ^ 2
              ≤ ∑ k, ∑ d ∈ Finset.range m, (dyadic_indicator a₀ (S k τ) d μ : ℝ) :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun d _ => hle k d
            _ ≤ ∑ k, S k τ (Real.log (a₀ / μ)) := Finset.sum_le_sum fun k _ => by
                obtain ⟨M, hM⟩ := logHeight_nat_bound k τ (Real.log (a₀ / μ))
                simp only [eval_indicator_log_formula hμ0, hM]
                exact sum_indicator_le_m m M
            _ ≤ n := h_sum_bound_11 τ _
        · rw [Set.indicator_apply, if_neg hmem, mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => ?_)
          have h_poly_coeff_nonneg : (dyadic_indicator a₀ (S k τ) d μ : ℝ) = 0 := by
            by_contra kernel_nonzero_2
            exact hmem (hAs k τ d μ kernel_nonzero_2)
          have hB0 : (E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ : ℝ) = 0 := by
            by_contra kernel_nonzero_2
            exact hmem (hBs k τ d μ kernel_nonzero_2)
          rw [h_poly_coeff_nonneg, hB0]
          norm_num
    calc ∑ k, ∑ d ∈ Finset.range m,
          ((dyadic_indicator a₀ (S k τ) d μ : ℝ) - E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) ^ 2 / μ
        = (∑ k, ∑ d ∈ Finset.range m,
            ((dyadic_indicator a₀ (S k τ) d μ : ℝ) - E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) ^ 2) * μ⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => div_eq_mul_inv _ _
      _ ≤ ((n : ℝ) * (Set.Ioc E.g.β (E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator
            (1 : ℝ → ℝ) μ) * μ⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hμ0.le)
      _ = R τ μ := by
          simp only [hR]
          rw [sub_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
  have h_beta_le : E.g.β ≤ E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hη.le))
  have hI1 : ∫ μ in Set.Ioi 0, (Set.Ioc E.g.β (E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup)).indicator (1 : ℝ → ℝ) μ * 1 / μ =
      E.alg_closure_zmod_p_unitary_approximation_setup * E.N₁ * E.g.η := by
    rw [integral_indicator_over_mu_eq_log hβ h_beta_le]
    simp only [exponential_threshold_diophantine_approximation_main_10]
    rw [mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have hI2 : ∀ j, ∫ μ in Set.Ioi 0, (Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)).indicator
      (1 : ℝ → ℝ) μ * 1 / μ = E.eta_times_n1_minus_one := by
    intro j
    rw [integral_indicator_over_mu_eq_log (hpos j) (le_mul_of_one_le_right (hpos j).le (Real.one_le_exp h_eta_times_n1)),
      mul_div_cancel_left₀ _ (hpos j).ne', Real.log_exp]
  have hint : ∀ τ, ∫ μ in Set.Ioi 0, R τ μ = n * (E.alg_closure_zmod_p_unitary_approximation_setup * E.N₁ * E.g.η) - (good τ).card * (n * E.eta_times_n1_minus_one) := by
    intro τ
    simp only [hR]
    rw [integral_sub ((integrable_indicator_over_mu hβ).const_mul _)
      (integrable_finset_sum _ fun j _ => (integrable_indicator_over_mu (hpos j)).const_mul _),
      integral_finset_sum _ fun j _ => (integrable_indicator_over_mu (hpos j)).const_mul _]
    simp only [integral_const_mul, hI1, hI2, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ τ, (E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) ≤ (good τ).card + J := by
    intro τ
    set option_condition := (Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter (fun j => ¬ ∀ v ∈ s τ,
      v < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ∨ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) < v) with ht_result
    have hsub : Finset.range E.alg_closure_zmod_p_unitary_approximation_setup ⊆ good τ ∪ option_condition := by
      intro j hj
      by_cases hP : ∀ v ∈ s τ, v < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ∨
          Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) < v
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, hP⟩)
    have h_card_bound_63 : option_condition.card ≤ J := by
      refine le_trans ?_ (hs τ)
      have hex : ∀ j ∈ option_condition, ∃ v ∈ s τ, Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ≤ v ∧
          v ≤ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) := by
        intro j hj
        have hj' := (Finset.mem_filter.1 hj).2
        push_neg at hj'
        exact hj'
      refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s τ,
          Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ≤ v ∧ v ≤ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j)
        then hj.choose else 0) ?_ ?_
      · intro j hj
        have he := hex j (Finset.mem_coe.1 hj)
        simp only [dif_pos he]
        exact Finset.mem_coe.2 he.choose_spec.1
      · intro j hj j' hj' heq
        have he := hex j (Finset.mem_coe.1 hj)
        have coroot_commutes_with_other_e := hex j' (Finset.mem_coe.1 hj')
        simp only [dif_pos he, dif_pos coroot_commutes_with_other_e] at heq
        have c1 := he.choose_spec.2
        have c2 := coroot_commutes_with_other_e.choose_spec.2
        rw [← heq] at c2
        exact log_integral_indicator_bounds.index_uniqueness_by_log_interval E ha c1.1 c1.2 c2.1 c2.2
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    have h2 : ((E.alg_closure_zmod_p_unitary_approximation_setup : ℕ) : ℝ) ≤ ((good τ).card + option_condition.card : ℕ) := by exact_mod_cast h1
    have h3 : (option_condition.card : ℝ) ≤ J := by exact_mod_cast h_card_bound_63
    push_cast at h2
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∑ k, energy_form m (fun τ => dyadic_indicator a₀ (S k τ)) (E.mk_word (floor_of_sinf_over_image E a₀ (S k)))
      = ∑ k, ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0,
          ((dyadic_indicator a₀ (S k τ) d μ : ℝ) - E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) ^ 2 / μ :=
        Finset.sum_congr rfl fun k _ => pairing_as_sum_of_squares m _ _ (h_idempotent_9 k) (h_place_height k) (hab k)
    _ = ∑ τ, ∫ μ in Set.Ioi 0, ∑ k, ∑ d ∈ Finset.range m,
          ((dyadic_indicator a₀ (S k τ) d μ : ℝ) - E.mk_word (floor_of_sinf_over_image E a₀ (S k)) τ d μ) ^ 2 / μ := by
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun τ _ => ?_)
        symm
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finset_sum]
          exact fun d _ => iterated_deriv_eq k τ d
        · exact fun k _ => integrable_finset_sum _ fun d _ => iterated_deriv_eq k τ d
    _ ≤ ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0, R τ μ := Finset.sum_le_sum fun τ _ =>
        setIntegral_mono_on (integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun d _ => iterated_deriv_eq k τ d)
          (h_ev_eq τ) measurableSet_Ioi (existence_special_eigenvector τ)
    _ ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, (n : ℝ) * (E.alg_closure_zmod_p_unitary_approximation_setup * E.g.η + J * (E.eta_times_n1_minus_one + 2 * E.g.η)) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [hint τ]
        have hL : E.eta_times_n1_minus_one = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
        have hc := hcard τ
        have h1 : ((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) - (good τ).card) * E.eta_times_n1_minus_one ≤ J * E.eta_times_n1_minus_one :=
          mul_le_mul_of_nonneg_right (by linarith) h_eta_times_n1
        have h3 : (n : ℝ) * (E.alg_closure_zmod_p_unitary_approximation_setup * E.N₁ * E.g.η) - (good τ).card * (n * E.eta_times_n1_minus_one) =
            n * (E.alg_closure_zmod_p_unitary_approximation_setup * E.g.η) + n * (((E.alg_closure_zmod_p_unitary_approximation_setup : ℝ) - (good τ).card) * E.eta_times_n1_minus_one) := by
          rw [hL]; ring
        nlinarith [mul_le_mul_of_nonneg_left h1 hn, mul_nonneg (mul_nonneg hn (Nat.cast_nonneg J)) hη.le]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end spectral_character_approximation.log_integral_indicator_bounds
