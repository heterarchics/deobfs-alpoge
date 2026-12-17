module
public import Proofs.bounded_count_existence
public import Proofs.step_function_partition

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace spectral_character_approximation.lattice_approximation_and_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weak_to_strong_property {c : ℕ} {w : main_construction_data_additive_combinatorics_sieve L} {cp : ext_group_action_structure w.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data w.tomasking_structure cp p)
    (hS : local_approximation_property_lattice_approximation_and_height_bounds c w S) : local_approximation_property_with_shift c w S := by
  intro sc g hR hp σ₀ σ₁ _ _ _ _ j hcard τ approx_condition_A hφ hf l Lw opaque_X_property_from_group_data hout hL h_remainder_5 N _ witt_vector_root_data hp_decomp _ _ _ _ X T₀ T₁ h_diff_in_ideal_2 h_one_le_norm
    h_cubic reindexed_Q _ U hU hU₀ hU₁ hQb hE hN hN' u u' hu hu' log_height_bound_6 modular_diff_deriv V₀ V₀' v_bound_2 h_9 hq hq' x x' hx hx'
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have iterated_tower_bounds_2 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have not_indep_x : ∀ i, (approx_condition_A (some (.inr j), τ)).f i ≤ (approx_condition_A (none, τ)).f i ∧
      (approx_condition_A (none, τ)).f i ≤ (approx_condition_A (some (.inr j), τ)).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + Lw
    · rw [opaque_X_property_from_group_data i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have h_bound_70 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) :=
    additive_combinatorics_sieve.exponential_monotonicity g (by omega)
  have hhi : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := additive_combinatorics_sieve.exponential_monotonicity g (show min (l + Lw) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have eval_rename_sum_inr_eq_aeval_map : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have h_ratio_in_oval : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      ((p.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + Lw) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + Lw := by
      exact_mod_cast (show min (l + Lw) g.K ≤ min l g.K + Lw by omega)
    linarith
  have h_encard_union_bound : ∀ m μ, (approx_condition_A (some (.inr j), τ)).iterative_join m μ ≤ (approx_condition_A (none, τ)).iterative_join m μ ∧
      (approx_condition_A (none, τ)).iterative_join (m + 1) μ ≤ (approx_condition_A (some (.inr j), τ)).iterative_join m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.pairing_map i
    · obtain ⟨i, hi, h_is_integral_8⟩ := hμ
      have key : ∀ (s : CoefficientData g) (m : ℕ), s.iterative_join m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => additive_combinatorics_sieve.step_function_value_on_partition s hi h_is_integral_8 m
      simp only [key, hφ]
      exact ⟨additive_combinatorics_sieve.indicator_monotone_in_threshold (not_indep_x i).1, additive_combinatorics_sieve.shifted_indicator_inequality (not_indep_x i).2⟩
    · push_neg at hμ
      simp only [additive_combinatorics_sieve.step_function_zero_outside_partition _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((approx_condition_A (none, τ)).iterative_join m μ : ℝ) - (approx_condition_A (some (.inr j), τ)).iterative_join m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((approx_condition_A (none, τ)).iterative_join m μ : ℝ) - (approx_condition_A (some (.inr j), τ)).iterative_join m μ) ∧
        g.β * (((approx_condition_A (none, τ)).iterative_join m μ : ℝ) - (approx_condition_A (some (.inr j), τ)).iterative_join m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.pairing_map i
    · obtain ⟨i, hi, h_is_integral_8⟩ := hμ
      have key : ∀ (s : CoefficientData g) (m : ℕ), s.iterative_join m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => additive_combinatorics_sieve.step_function_value_on_partition s hi h_is_integral_8 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + Lw
      · have hfi := opaque_X_property_from_group_data i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (approx_condition_A (some (.inr j), τ)).f i := by
          by_contra kernel_nonzero_2
          rcases Nat.lt_or_gt_of_ne kernel_nonzero_2 with h1 | h1
          · simp [h1, show m < (approx_condition_A (some (.inr j), τ)).f i + 1 by omega] at hd
          · simp [show ¬ m < (approx_condition_A (some (.inr j), τ)).f i + 1 by omega,
              show ¬ m < (approx_condition_A (some (.inr j), τ)).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((approx_condition_A (some (.inr j), τ)).f i)), if_neg (lt_irrefl ((approx_condition_A (some (.inr j), τ)).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_is_integral_8.1
        have d_pow_ineq : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_is_integral_8.2
        have e1 := additive_combinatorics_sieve.exponential_monotonicity g (show min l g.K ≤ i by omega)
        have e2 := additive_combinatorics_sieve.exponential_monotonicity g (show i + 1 ≤ min (l + Lw) g.K by omega)
        rw [Nat.cast_succ] at e2
        have eval_rename_sum_inr_eq_aeval_map : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le iterated_tower_bounds_2, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [additive_combinatorics_sieve.step_function_zero_outside_partition _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  have heq : ∀ τ', τ' ≠ τ → (approx_condition_A (none, τ')).iterative_join = (approx_condition_A (some (.inr j), τ')).iterative_join := by
    intro τ' hτ'
    funext m μ
    unfold CoefficientData.iterative_join
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ (none, τ') i, hφ (some (.inr j), τ') i, h_remainder_5 τ' hτ' i]
  let theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q :=
    { j := j, τ := τ, card := hcard, a := fun α => (approx_condition_A α).iterative_join,
      iterative_join := fun α => additive_combinatorics_sieve.step_function_support_bounded (approx_condition_A α) (hf α), consistent_weighting_4 := fun α => additive_combinatorics_sieve.step_function_is_valid (approx_condition_A α),
      le_one := fun α => additive_combinatorics_sieve.step_function_bounded_by_one_additive_combinatorics_sieve (approx_condition_A α), scaled_power_matrix := g.β, beta_le_complexity := le_rfl,
      masking_complexity_bound := le_mul_of_one_le_right hβ.le iterated_tower_bounds_2, int := h_encard_union_bound, distance_p1X_2L := fun m μ hd => (hdiff m μ hd).2,
      eq := heq, X := X, T₀ := T₀, T₁ := T₁, card_le_exp_t_2 := h_diff_in_ideal_2, card_le_exp_t := h_one_le_norm, unit_interval_measure := h_cubic, U := U, proper_action_2 := hU,
      measurable_inl_x := hU₀, measurable_on_inr := hU₁, h_galois_bound_3 := hQb, galois_embedding := hE, h_galois_bound_4 := ⟨hN, hN'⟩ }
  exact hS sc g hR hp σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q theta_automorphic_forms _ _ hlo h_bound_70 hhi h_ratio_in_oval (fun m μ hd => (hdiff m μ hd).1)
    u u' hu hu' log_height_bound_6 modular_diff_deriv V₀ V₀' v_bound_2 h_9 hq hq' x x' hx hx'

theorem uniform_constant_exists_lattice_approximation_and_height_bounds_3 (hH : uniform_nonempty_property L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (cp : ext_group_action_structure w.toExt) (p : place_type_measure_minkowski_constructions L) (S : dense_embedding_data w.tomasking_structure cp p), local_approximation_property_with_shift c w S := by
  obtain ⟨c, hc⟩ := bounded_count_existence hH
  exact ⟨c, fun w cp p S => weak_to_strong_property S (hc w cp p S)⟩

end spectral_character_approximation.lattice_approximation_and_height_bounds
