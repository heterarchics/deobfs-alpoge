module
public import Proofs.galois_approximation_props
public import Proofs.field_sieve_separation
public import Proofs.parameter_restriction_witness
public import Proofs.step_function_partition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

theorem galois_number_field_property_field_galois_approximation_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : main_separation_property L) :
    local_uniqueness_property L := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨c, ?_⟩
  intro w sc g hR p hp σ₀ σ₁ _ _ _ _ j hcard τ S hφ hf l Lw opaque_X_property_from_group_data hout hL h_remainder_8 N _ witt_vector_root_data hp_decomp _ _ _ _ X T₀ T₁ h_diff_in_ideal h_one_le_norm
    h_cubic algebraic_closure_Q_in_C _ U hU hU₀ hU₁ hQb hE hN hN' u u' hu hu' log_height_bound_8 modular_diff_deriv V₀ V₀' v_bound h_15 hq hq' x x' hx hx'
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_3
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have iterated_tower_bounds_3 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have not_indep_x : ∀ i, (S (some (.inr j), τ)).f i ≤ (S (none, τ)).f i ∧
      (S (none, τ)).f i ≤ (S (some (.inr j), τ)).f i + 1 := by
    intro i
    by_cases hli : l ≤ i ∧ i < l + Lw
    · rw [opaque_X_property_from_group_data i hli.1 hli.2]; omega
    · rw [hout i (by omega)]; omega
  have hlo : g.β ≤ g.β * Real.exp ((min l g.K : ℕ) * g.η) :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
  have h_bound_66 : g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) :=
    additive_combinatorics_sieve.exponential_monotonicity g (by omega)
  have hhi : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) ≤ g.β * sc.T ^ 2 := by
    have e1 := additive_combinatorics_sieve.exponential_monotonicity g (show min (l + Lw) g.K ≤ g.K by omega)
    have e2 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hK hβ.le
    have g_inverse_lipschitz : g.β * sc.T ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
    linarith
  have h_ratio_in_oval : g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η) / (g.β * Real.exp ((min l g.K : ℕ) * g.η)) ≤
      ((p.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [mul_div_mul_left _ _ hβ.ne', ← Real.exp_sub, ← sub_mul]
    refine le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hη.le)) hL
    have : ((min (l + Lw) g.K : ℕ) : ℝ) ≤ (min l g.K : ℕ) + Lw := by
      exact_mod_cast (show min (l + Lw) g.K ≤ min l g.K + Lw by omega)
    linarith
  have h_encard_union_bound : ∀ m μ, (S (some (.inr j), τ)).iterative_join m μ ≤ (S (none, τ)).iterative_join m μ ∧
      (S (none, τ)).iterative_join (m + 1) μ ≤ (S (some (.inr j), τ)).iterative_join m μ := by
    intro m μ
    by_cases hμ : ∃ i < g.K, μ ∈ g.scaled_indicator i
    · obtain ⟨i, hi, h_is_integral_9⟩ := hμ
      have key : ∀ (s : CoefficientData g) (m : ℕ), s.iterative_join m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => additive_combinatorics_sieve.step_function_value_on_partition s hi h_is_integral_9 m
      simp only [key, hφ]
      exact ⟨additive_combinatorics_sieve.indicator_monotone_in_threshold (not_indep_x i).1, additive_combinatorics_sieve.shifted_indicator_inequality (not_indep_x i).2⟩
    · push_neg at hμ
      simp only [additive_combinatorics_sieve.step_function_zero_outside_partition _ hμ, le_refl, and_self]
  have hdiff : ∀ m μ, ((S (none, τ)).iterative_join m μ : ℝ) - (S (some (.inr j), τ)).iterative_join m μ ≠ 0 →
      (g.β * Real.exp ((min l g.K : ℕ) * g.η) ≤ μ ∧ μ ≤ g.β * Real.exp ((min (l + Lw) g.K : ℕ) * g.η)) ∧
        g.β / sc.T ^ 2 ≤ g.β * (((S (none, τ)).iterative_join m μ : ℝ) - (S (some (.inr j), τ)).iterative_join m μ) ∧
        g.β * (((S (none, τ)).iterative_join m μ : ℝ) - (S (some (.inr j), τ)).iterative_join m μ) ≤ μ := by
    intro m μ hd
    by_cases hμ : ∃ i < g.K, μ ∈ g.scaled_indicator i
    · obtain ⟨i, hi, h_is_integral_9⟩ := hμ
      have key : ∀ (s : CoefficientData g) (m : ℕ), s.iterative_join m μ = if m < s.f i then s.φ i else 0 :=
        fun s m => additive_combinatorics_sieve.step_function_value_on_partition s hi h_is_integral_9 m
      simp only [key, hφ] at hd ⊢
      by_cases hli : l ≤ i ∧ i < l + Lw
      · have hfi := opaque_X_property_from_group_data i hli.1 hli.2
        rw [hfi] at hd ⊢
        have hm : m = (S (some (.inr j), τ)).f i := by
          by_contra kernel_nonzero
          rcases Nat.lt_or_gt_of_ne kernel_nonzero with h1 | h1
          · simp [h1, show m < (S (some (.inr j), τ)).f i + 1 by omega] at hd
          · simp [show ¬ m < (S (some (.inr j), τ)).f i + 1 by omega,
              show ¬ m < (S (some (.inr j), τ)).f i by omega] at hd
        subst hm
        rw [if_pos (lt_add_one ((S (some (.inr j), τ)).f i)), if_neg (lt_irrefl ((S (some (.inr j), τ)).f i))]
        simp only [NNReal.coe_one, NNReal.coe_zero, sub_zero, mul_one]
        have hμ1 : g.β * Real.exp (i * g.η) < μ := h_is_integral_9.1
        have d_pow_ineq : μ ≤ g.β * Real.exp ((i + 1) * g.η) := h_is_integral_9.2
        have e1 := additive_combinatorics_sieve.exponential_monotonicity g (show min l g.K ≤ i by omega)
        have e2 := additive_combinatorics_sieve.exponential_monotonicity g (show i + 1 ≤ min (l + Lw) g.K by omega)
        rw [Nat.cast_succ] at e2
        have g_inverse_lipschitz : g.β ≤ g.β * Real.exp (i * g.η) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
        refine ⟨⟨by linarith, by linarith⟩, div_le_self hβ.le iterated_tower_bounds_3, by linarith⟩
      · rw [hout i (by omega)] at hd
        exact absurd (sub_self _) hd
    · push_neg at hμ
      simp only [additive_combinatorics_sieve.step_function_zero_outside_partition _ hμ, NNReal.coe_zero, sub_self, ne_eq, not_true_eq_false] at hd
  have heq : ∀ τ', τ' ≠ τ → (S (none, τ')).iterative_join = (S (some (.inr j), τ')).iterative_join := by
    intro τ' hτ'
    funext m μ
    unfold CoefficientData.iterative_join
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ (none, τ') i, hφ (some (.inr j), τ') i, h_remainder_8 τ' hτ' i]
  let signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C :=
    { j := j, τ := τ, card := hcard, a := fun α => (S α).iterative_join,
      iterative_join := fun α => additive_combinatorics_sieve.step_function_support_bounded (S α) (hf α), consistent_weighting_4 := fun α => additive_combinatorics_sieve.step_function_is_valid (S α),
      le_one := fun α => additive_combinatorics_sieve.step_function_bounded_by_one_additive_combinatorics_sieve (S α), matrix_entrywise_analytic_analytic_matrix_implicit_function := g.β, beta_le_complexity := le_rfl,
      masking_complexity_bound := le_mul_of_one_le_right hβ.le iterated_tower_bounds_3, int := h_encard_union_bound, val_power_bound := fun m μ hd => (hdiff m μ hd).2,
      eq := heq, X := X, T₀ := T₀, T₁ := T₁, card_le_exp_t_2 := h_diff_in_ideal, card_le_exp_t := h_one_le_norm, equiv_extension_preserves_injectivity := h_cubic, U := U, proper_action_2 := hU,
      measurable_inl_x := hU₀, measurable_on_inr := hU₁, h_galois_bound_2 := hQb, galois_embedding := hE, h_galois_bound_3 := ⟨hN, hN'⟩ }
  exact hc w sc g hR σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C signed_divisors p hp _ _ hlo h_bound_66 hhi h_ratio_in_oval (fun m μ hd => (hdiff m μ hd).1)
    u u' hu hu' log_height_bound_8 modular_diff_deriv V₀ V₀' v_bound h_15 hq hq' x x' hx hx'

theorem galois_number_field_property_alt (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : uniform_nonempty_property L) : local_uniqueness_property L :=
  galois_number_field_property_field_galois_approximation_2 L (apply_equiv_x hH)

end additive_combinatorics_sieve.Field.field_galois_approximation
