module
public import Proofs.bounded_index_compression_3
public import Proofs.approximation_transfer_2
public import Proofs.zmod_sieve_equidistribution
public import Proofs.zeta_approximation_sieve
public import Proofs.weighted_integral_cone
public import Proofs.modular_approximation_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression.integral_entropy_sieve_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.subexponential_matrix

theorem integral_bound_log_c {h c : ℝ} (hh : 0 < h) (hc : 1 ≤ c) {f : ℝ → ℝ} (rational_in_zmultiples_implies_zero : ∀ μ, 0 ≤ f μ)
    (hf1 : ∀ μ, f μ ≤ 1) (hs : ∀ μ, 0 < μ → f μ ≠ 0 → h < μ ∧ μ ≤ c * h) :
    ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ Real.log c := by
  have hch : h ≤ c * h := le_mul_of_one_le_left hh.le hc
  have hI : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc h (c * h)) := by
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h (c * h)) =>
      (ne_of_gt (lt_of_lt_of_le hh hμ.1))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg : Integrable ((Set.Ioc h (c * h)).indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) :=
    (hI.integrable_indicator measurableSet_Ioc).restrict
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h (c * h)).indicator (fun μ : ℝ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg ?_ hg ?_
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          exact div_nonneg (rational_in_zmultiples_implies_zero μ) (le_of_lt hμ)
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          have hμ0 : (0 : ℝ) < μ := hμ
          show f μ / μ ≤ _
          by_cases h0 : f μ = 0
          · rw [h0, zero_div]
            exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (hh.trans hx.1))) μ
          · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h (c * h) from hs μ hμ0 h0), div_eq_mul_inv]
            calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact hf1 μ
              _ = μ⁻¹ := one_mul _
    _ = ∫ μ in Set.Ioc h (c * h), μ⁻¹ := by
        have hsub : Set.Ioc h (c * h) ∩ Set.Ioi 0 = Set.Ioc h (c * h) :=
          Set.inter_eq_left.2 fun μ hμ => Set.mem_Ioi.2 (hh.trans hμ.1)
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub]
    _ = Real.log c := by
        rw [← intervalIntegral.integral_of_le hch, integral_inv_of_pos hh (hh.trans_le hch),
          mul_div_assoc, div_self hh.ne', mul_one]

theorem coefficient_nonzero_characterization {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hW : parameter_conditions η f)
    (hf : ∀ ℓ k, f ℓ k ≤ r) (α : Λ × Fin (r + 1)) (j : ℕ) (μ : ℝ)
    (kernel_nonzero_2 : (wrapped_shifted_frequency_grid r f α).iterative_join h η j μ ≠ 0) :
    (wrapped_shifted_frequency_grid r f α).iterative_join h η j μ = 1 ∧ j < r ∧ h < μ ∧ μ ≤ 1.8 * h := by
  unfold grid_function_type.iterative_join at kernel_nonzero_2 ⊢
  split_ifs at kernel_nonzero_2 ⊢ with hμ
  · set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    unfold wrapped_shifted_frequency_grid grid_function_type.exists_J_prime_halved at kernel_nonzero_2 ⊢
    split_ifs at kernel_nonzero_2 ⊢ with hj
    · have hs := α.2.isLt
      have hd : f α.1 k ≠ 0 := by
        intro h0
        unfold shifted_frequency_function at hj
        rw [h0] at hj
        omega
      obtain ⟨transition_matrix_existence, from_membership⟩ := hW α.1 k hd
      have hdl : shifted_frequency_function r f α k ≤ r := by
        unfold shifted_frequency_function
        have := hf α.1 k
        omega
      have obtain_component : 0 < μ / h := div_pos hμ hh
      refine ⟨rfl, lt_of_lt_of_le hj hdl, ?_, ?_⟩
      · have h1 : (k : ℝ) < Real.log (μ / h) / η := by
          have := Int.ceil_lt_add_one (Real.log (μ / h) / η)
          rw [hk]
          push_cast
          linarith
        have h_zero_ne_k : (0 : ℝ) ≤ k := by exact_mod_cast transition_matrix_existence
        have h2 : 0 < Real.log (μ / h) := by
          have := (lt_div_iff₀ hη).1 h1
          nlinarith
        have h3 : 1 < μ / h := by
          by_contra hc
          exact absurd (Real.log_nonpos obtain_component.le (not_lt.1 hc)) (not_le.2 h2)
        rwa [one_lt_div hh] at h3
      · have h1 : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
          rw [hk]
          push_cast
          simpa using Int.le_ceil (Real.log (μ / h) / η)
        have h2 : Real.log (μ / h) ≤ (k + 1) * η := by rwa [div_le_iff₀ hη] at h1
        have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
          rw [← Real.exp_log obtain_component]
          exact Real.exp_le_exp.2 h2
        have h4 := h3.trans from_membership
        rwa [div_le_iff₀ hh] at h4
    · exact absurd rfl kernel_nonzero_2
  · exact absurd rfl kernel_nonzero_2

theorem entropy_bound_log_1_8 {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (hW : parameter_conditions η f) (hf : ∀ ℓ k, f ℓ k ≤ r) (α : Λ × Fin (r + 1)) (N : ℕ) :
    weighted_integral_sum_additive_combinatorics_sieve N ((wrapped_shifted_frequency_grid r f α).iterative_join h η) ((wrapped_shifted_frequency_grid r f α).iterative_join h η) ≤ r * Real.log 1.8 := by
  have hl : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have log_height_bound : ∀ j, ∫ μ in Set.Ioi (0 : ℝ),
      ((wrapped_shifted_frequency_grid r f α).iterative_join h η j μ : ℝ) * (wrapped_shifted_frequency_grid r f α).iterative_join h η j μ / μ ≤
        if j < r then Real.log 1.8 else 0 := by
    intro j
    split_ifs with hj
    · refine integral_bound_log_c hh (by norm_num)
        (fun μ => mul_nonneg ((wrapped_shifted_frequency_grid r f α).iterative_join h η j μ).2 ((wrapped_shifted_frequency_grid r f α).iterative_join h η j μ).2)
        (fun μ => ?_) (fun μ _ h0 => ?_)
      · by_cases h0 : (wrapped_shifted_frequency_grid r f α).iterative_join h η j μ = 0
        · simp [h0]
        · rw [(coefficient_nonzero_characterization hh hη hW hf α j μ h0).1]
          simp
      · have k_nonneg : (wrapped_shifted_frequency_grid r f α).iterative_join h η j μ ≠ 0 := by
          intro e
          apply h0
          simp [e]
        exact (coefficient_nonzero_characterization hh hη hW hf α j μ k_nonneg).2.2
    · have h0 : ∀ μ, (wrapped_shifted_frequency_grid r f α).iterative_join h η j μ = 0 := fun μ => by
        by_contra kernel_nonzero_2
        exact hj (coefficient_nonzero_characterization hh hη hW hf α j μ kernel_nonzero_2).2.1
      simp [h0]
  unfold weighted_integral_sum_additive_combinatorics_sieve
  calc ∑ j ∈ Finset.range N, ∫ μ in Set.Ioi (0 : ℝ),
        ((wrapped_shifted_frequency_grid r f α).iterative_join h η j μ : ℝ) * (wrapped_shifted_frequency_grid r f α).iterative_join h η j μ / μ
      ≤ ∑ j ∈ Finset.range N, (if j < r then Real.log 1.8 else 0) :=
        Finset.sum_le_sum fun j _ => log_height_bound j
    _ ≤ ∑ j ∈ Finset.range r, Real.log 1.8 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => hl)
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact hj.2
    _ = r * Real.log 1.8 := by simp

theorem y_component_error_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {n h₀ : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {qs : ℕ} [NeZero qs] {D R o ε : ℝ} (hT : zmod_equidistribution_main.sieve_condition sc) (hh : 1 ≤ h) (hη : 0 < η)
    (eta_bound : η ≤ 1 / 10 ^ 4) (hε : 0 ≤ ε)
    (s : spectral_character_approximation.canonical_submodule_pair.approximation_data_admissible_function_sieve w sc h η (spectral_character_approximation.subexponential_matrix.wrapped_shifted_frequency_grid n (count_from_product_element η (1 / 20) n h₀ (Φ := Φ))) (fun _ => qs) D R o ε) :
    matrix_word_data.y_common_value s.y ≤ ε * Real.sqrt (Fintype.card (product_with_bounded_index Φ (1 / 20) n h₀ × Fin (n + 1))) +
      Real.sqrt (Fintype.card (product_with_bounded_index Φ (1 / 20) n h₀ × Fin (n + 1)) * (n + 1)) := by
  have analytic_approx : 1 / sc.T ≤ 1 := by
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
    exact (div_le_one (by linarith)).2 h1
  have hW := holds_for_count (r := n) (h₀ := h₀) (Φ := Φ) hη (by norm_num : (0 : ℝ) < 1 / 20) le_rfl
  have hl : Real.log 1.8 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have hcell : ∀ α, corner_distance_structure (s.ζ α).toapproximation_data_field_sieve_construction (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (ZMod qs)) (Real.sqrt (n + 1)) := by
    intro α X hX
    have h1 := (abs_le.1 ((s.good α).sq_norm_eq_integral_sq X hX)).2
    have h2 := entropy_bound_log_1_8 (lt_of_lt_of_le one_pos hh) hη hW (count_bounded_by_r η (1 / 20) n h₀) α sc.n
    have h3 : norm_from_origin ((s.ζ α).Y X) ^ 2 ≤ n + 1 := by
      have := mul_le_of_le_one_right (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hl
      linarith
    show norm_from_origin ((s.ζ α).Y X) ≤ _
    exact (le_abs_self _).trans (Real.abs_le_sqrt h3)
  have hpi := corner_distance_structure.iInf_mem_x hcell
  unfold y_common_value
  split_ifs with hX
  · have hy := s.Z_satisfies_relation _ hX.choose_spec
    have hp := hpi _ hX.choose_spec
    have hz : (approximation_data_field_sieve_construction.iInf_mem_x fun _ : product_with_bounded_index Φ (1 / 20) n h₀ × Fin (n + 1) => (matrix_word_data.zero_2 : approximation_data_field_sieve_construction w (ZMod qs))).Y
        hX.choose = 0 := sum_zero_is_zero_cone_insert_inner_product _
    have hsum : ∑ _ : product_with_bounded_index Φ (1 / 20) n h₀ × Fin (n + 1), Real.sqrt (n + 1) ^ 2 =
        Fintype.card (product_with_bounded_index Φ (1 / 20) n h₀ × Fin (n + 1)) * ((n : ℝ) + 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sq_sqrt (by positivity)]
    rw [hz, hsum] at hp
    calc norm_from_origin (s.y.Y hX.choose) = dist (s.y.Y hX.choose) 0 := rfl
      _ ≤ dist (s.y.Y hX.choose) ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y hX.choose) +
          dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction).Y hX.choose) 0 := dist_triangle _ _ _
      _ ≤ _ := add_le_add hy hp
  · positivity

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression.integral_entropy_sieve_bounds
