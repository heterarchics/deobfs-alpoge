module

public import Proofs.orthogonal_update_property

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

theorem exponential_monotonicity (g : Parameters) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.h_eta_pos_3.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.beta_pos_x.le

theorem disjoint_indexed_sets (g : Parameters) {i i' : ℕ} (h : i ≠ i') : Disjoint (g.scaled_indicator i) (g.scaled_indicator i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [Parameters.scaled_indicator, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := exponential_monotonicity g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := exponential_monotonicity g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem step_function_value_on_partition {g : Parameters} (s : CoefficientData g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.scaled_indicator i) (m : ℕ) :
    s.iterative_join m μ = if m < s.f i then s.φ i else 0 := by
  unfold CoefficientData.iterative_join
  rw [Finset.sum_eq_single i]
  · simp [Set.indicator_apply, hμ]
  · intro i' _ kernel_nonzero
    have hn : μ ∉ g.scaled_indicator i' := fun h' => Set.disjoint_left.1 (disjoint_indexed_sets g kernel_nonzero) h' hμ
    simp [Set.indicator_apply, hn]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

theorem step_function_zero_outside_partition {g : Parameters} (s : CoefficientData g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.scaled_indicator i) (m : ℕ) :
    s.iterative_join m μ = 0 := by
  unfold CoefficientData.iterative_join
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [Set.indicator_apply, hμ i (Finset.mem_range.1 hi)]

theorem step_function_bounded_by_one_additive_combinatorics_sieve {g : Parameters} (s : CoefficientData g) (m : ℕ) (μ : ℝ) : s.iterative_join m μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.scaled_indicator i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [step_function_value_on_partition s hi hμ]
    split_ifs
    · exact s.phi_le_one i
    · exact zero_le_one
  · push_neg at h
    rw [step_function_zero_outside_partition s h]
    exact zero_le_one

theorem step_function_support_bounded {g : Parameters} (s : CoefficientData g) {n : ℕ} (hf : ∀ i, s.f i ≤ n) : decreasing_truncated_sequence_prop n s.iterative_join := by
  refine ⟨fun m => ?_, ⟨1, step_function_bounded_by_one_additive_combinatorics_sieve s⟩, fun m μ => ?_, fun m hm => ?_⟩
  · change Measurable fun μ => ∑ i ∈ Finset.range g.K,
      (if m < s.f i then s.φ i * (g.scaled_indicator i).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : m < s.f i
    · simp only [h, if_true]
      exact (measurable_one.indicator (by unfold Parameters.scaled_indicator; exact measurableSet_Ioc)).const_mul _
    · simp only [h, if_false]
      exact measurable_const
  · unfold CoefficientData.iterative_join
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · exact zero_le
    · exact le_rfl
  · funext μ
    simp only [CoefficientData.iterative_join, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : ¬ m < s.f i := by have := hf i; omega
    simp [hn]

theorem step_function_is_valid {g : Parameters} (s : CoefficientData g) : g.consistent_weighting s.iterative_join := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => step_function_zero_outside_partition s hμ m⟩
  rw [step_function_value_on_partition s hi hμ, step_function_value_on_partition s hi hμ']

theorem indicator_monotone_in_threshold {m a b : ℕ} (h : a ≤ b) :
    (if m < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 h) h2
  · exact zero_le_one
  · exact le_rfl

theorem shifted_indicator_inequality {m a b : ℕ} (h : a ≤ b + 1) :
    (if m + 1 < a then (1 : ℝ≥0) else 0) ≤ if m < b then 1 else 0 := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (by omega) h2
  · exact zero_le_one
  · exact le_rfl

theorem galois_number_field_property_alt (h : uniform_nonempty_property) : local_uniqueness_property := by
  obtain ⟨c, hc⟩ := apply_equiv_x h
  refine ⟨c, ?_⟩
  intro w sc g hR q₀ hq₀ σ₀ σ₁ _ _ _ _ j hcard S hφ hf l L opaque_X_property_from_group_data hout hL N _ witt_vector_root_data hp_decomp _ _ _ _ X T₀ T₁ h_diff_in_ideal h_one_le_norm
    h_cubic algebraic_closure_Q_in_C _ U hU hU₀ hU₁ hQb hE hN hN' u u' h_u_le_pow13 hu hu' V₀ V₀' v_bound h_15 hp hp' x x' hx hx'
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_3
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have iterated_tower_bounds_3 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.2.2.1
  have not_indep_x : ∀ i, (S (some (.inr j))).f i ≤ (S none).f i ∧ (S none).f i ≤ (S (some (.inr j))).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + L
    · rw [opaque_X_property_from_group_data i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have h_bound_66 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) :=
    exponential_monotonicity g (by omega)
  have hhi : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := exponential_monotonicity g (show min (l + L) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have g_inverse_lipschitz : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have h_ratio_in_oval : g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      q₀ * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + L) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + L := by
      exact_mod_cast (show min (l + L) g.K ≤ min l g.K + L by omega)
    linarith
  have h_encard_union_bound : ∀ m μ, (S (some (.inr j))).iterative_join m μ ≤ (S none).iterative_join m μ ∧
      (S none).iterative_join (m + 1) μ ≤ (S (some (.inr j))).iterative_join m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.scaled_indicator i
    · obtain ⟨i, hi, h_is_integral_9⟩ := hμ
      have key : ∀ (s : CoefficientData g) (m : ℕ), s.iterative_join m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => step_function_value_on_partition s hi h_is_integral_9 m
      simp only [key, hφ]
      exact ⟨indicator_monotone_in_threshold (not_indep_x i).1, shifted_indicator_inequality (not_indep_x i).2⟩
    · push_neg at hμ
      simp only [step_function_zero_outside_partition _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((S none).iterative_join m μ : ℝ) - (S (some (.inr j))).iterative_join m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + L) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((S none).iterative_join m μ : ℝ) - (S (some (.inr j))).iterative_join m μ) ∧
        g.β * (((S none).iterative_join m μ : ℝ) - (S (some (.inr j))).iterative_join m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.scaled_indicator i
    · obtain ⟨i, hi, h_is_integral_9⟩ := hμ
      have key : ∀ (s : CoefficientData g) (m : ℕ), s.iterative_join m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => step_function_value_on_partition s hi h_is_integral_9 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + L
      · have hfi := opaque_X_property_from_group_data i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (S (some (.inr j))).f i := by
          by_contra kernel_nonzero
          rcases Nat.lt_or_gt_of_ne kernel_nonzero with h1 | h1
          · simp [h1, show m < (S (some (.inr j))).f i + 1 by omega] at hd
          · simp [show ¬ m < (S (some (.inr j))).f i + 1 by omega, show ¬ m < (S (some (.inr j))).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((S (some (.inr j))).f i)), if_neg (lt_irrefl ((S (some (.inr j))).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_is_integral_9.1
        have d_pow_ineq : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_is_integral_9.2
        have e1 := exponential_monotonicity g (show min l g.K ≤ i by omega)
        have e2 := exponential_monotonicity g (show i + 1 ≤ min (l + L) g.K by omega)
        rw [Nat.cast_succ] at e2
        have g_inverse_lipschitz : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le iterated_tower_bounds_3, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [step_function_zero_outside_partition _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  exact hc w sc g hR q₀ hq₀ σ₀ σ₁ j hcard (fun α => (S α).iterative_join) (fun α => step_function_support_bounded (S α) (hf α))
    (fun α => step_function_is_valid (S α)) (fun α => step_function_bounded_by_one_additive_combinatorics_sieve (S α)) g.β _ _ le_rfl
    (le_mul_of_one_le_right hβ.le iterated_tower_bounds_3) hlo h_bound_66 hhi h_ratio_in_oval h_encard_union_bound hdiff N witt_vector_root_data hp_decomp X T₀ T₁ h_diff_in_ideal h_one_le_norm h_cubic algebraic_closure_Q_in_C U hU
    hU₀ hU₁ hQb hE hN hN' u u' h_u_le_pow13 hu hu' V₀ V₀' v_bound h_15 hp hp' x x' hx hx'

end additive_combinatorics_sieve
