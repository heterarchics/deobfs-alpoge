module
public import Proofs.integral_exp_log_bounds
public import Proofs.step_function_exponential

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal
noncomputable section
namespace additive_combinatorics_sieve
namespace step_function_integral_and_exponential_bounds

variable {A : ℕ} {φ : ℝ → ℝ} {P₁ Q₁ P₂ Q₂ : ℝ}

theorem energy_upper_bound_by_sum (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_valuation_filtration_2 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂)) {μ : ℝ}
    (hμ : 0 < μ) :
    ∑ α ∈ Finset.range A, (orbit_set_def A α (φ μ) - if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0) ≤
      (if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) := by
  refine le_trans (sum_scaled_ramp_minus_indicator_bound A (hx μ)) ?_
  have h0 : (0 : ℝ) ≤ if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0 := by split_ifs <;> norm_num
  have k_nonneg : (0 : ℝ) ≤ if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0 := by split_ifs <;> norm_num
  by_cases h : 0 < φ μ ∧ φ μ < 1
  · rw [if_pos h]
    rcases h_valuation_filtration_2 μ hμ h.1 h.2 with h1 | h1
    · rw [if_pos h1]; linarith
    · rw [if_pos (show P₂ ≤ μ ∧ μ ≤ Q₂ from h1)]; linarith
  · rw [if_neg h]; linarith

theorem single_term_discrepancy_bounded (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_valuation_filtration_2 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂)) {μ : ℝ}
    (hμ : 0 < μ) {α : ℕ} (hα : α < A) :
    orbit_set_def A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0) ≤
      (if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) :=
  le_trans (Finset.single_le_sum (f := fun β => orbit_set_def A β (φ μ) - if (β : ℝ) + 1 ≤ A * φ μ then 1 else 0)
    (fun β _ => sub_nonneg.2 (ramp_lower_bound_by_indicator A β _)) (Finset.mem_range.2 hα)) (energy_upper_bound_by_sum hx h_valuation_filtration_2 hμ)

theorem g_function_indicator_form (g : Parameters) {i t : ℕ} (is_match_at : i ≤ t) (μ : ℝ) :
    ((g.interval_indicator_sum i t 0 μ : ℝ≥0) : ℝ) =
      if g.β * Real.exp (i * g.η) < μ ∧ μ ≤ g.β * Real.exp (t * g.η) then 1 else 0 := by
  rw [step_function_as_Ioc_indicator g is_match_at μ, Set.indicator_apply]
  simp only [Set.mem_Ioc]
  split_ifs <;> simp

theorem eval_measurable (g : Parameters) (i t : ℕ) :
    Measurable (fun μ => ((g.interval_indicator_sum i t 0 μ : ℝ≥0) : ℝ)) := by
  apply measurable_coe_nnreal_real.comp
  have e : g.interval_indicator_sum i t 0 = fun μ => ∑ k ∈ Finset.Ico i t, (g.scaled_indicator k).indicator 1 μ := by
    funext μ
    simp [Parameters.interval_indicator_sum]
  rw [e]
  exact Finset.measurable_sum _ (fun k _ => measurable_one.indicator (by unfold Parameters.scaled_indicator; exact measurableSet_Ioc))

theorem indicator_sum_to_integral_bound {a b P Q R S T U W X μ : ℝ} (hμ : 0 < μ)
    (h : a ≤ (if P ≤ μ ∧ μ ≤ Q then 1 else 0) + (if R ≤ μ ∧ μ ≤ S then 1 else 0) +
      (if T ≤ μ ∧ μ ≤ U then 1 else 0) + (if W ≤ μ ∧ μ ≤ X then 1 else 0)) (hb : b = a / μ) :
    b ≤ (Set.Icc P Q).indicator (fun μ : ℝ => 1 / μ) μ + (Set.Icc R S).indicator (fun μ : ℝ => 1 / μ) μ +
      (Set.Icc T U).indicator (fun μ : ℝ => 1 / μ) μ + (Set.Icc W X).indicator (fun μ : ℝ => 1 / μ) μ := by
  rw [transform_of_base_orbit, transform_of_base_orbit, transform_of_base_orbit, transform_of_base_orbit, ← add_div, ← add_div, ← add_div, hb]
  exact div_le_div_of_nonneg_right h hμ.le

theorem weighted_integral_bound_step_function_integral_and_exponential_bounds (g : Parameters) (h_max_ideal_prop : Measurable φ) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1)
    (h_valuation_filtration_2 : ∀ μ, 0 < μ → 0 < φ μ → φ μ < 1 → (P₁ ≤ μ ∧ μ ≤ Q₁) ∨ (P₂ ≤ μ ∧ μ ≤ Q₂))
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (h_p1_le_q1 : P₁ ≤ Q₁) (hp2_le_q2 : P₂ ≤ Q₂) (u v : ℕ → ℝ) (iA commuting_subalgebra_def : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hu : ∀ α < A, 0 < u α) (boolean_component_weight : ∀ α < A, 0 < v α)
    (hU : ∀ α < A, u α ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) < u α * Real.exp g.η)
    (hV : ∀ α < A, v α ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η) ∧ g.β * Real.exp (commuting_subalgebra_def α * g.η) < v α * Real.exp g.η)
    (is_match_at : ∀ α < A, iA α ≤ commuting_subalgebra_def α) :
    ∑ α ∈ Finset.range A, ∫ μ in Set.Ioi (0 : ℝ),
        (orbit_set_def A α (φ μ) - ((g.interval_indicator_sum (iA α) (commuting_subalgebra_def α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ ≤
      (Real.log Q₁ - Real.log P₁) + (Real.log Q₂ - Real.log P₂) + A * (2 * g.η) := by
  have existence_special_eigenvector : ∀ α < A, ∀ μ, 0 < μ → (orbit_set_def A α (φ μ) - ((g.interval_indicator_sum (iA α) (commuting_subalgebra_def α) 0 μ : ℝ≥0) : ℝ)) ^ 2 ≤
      (orbit_set_def A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
        ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
          (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η) then 1 else 0)) := by
    intro α hα μ hμ
    rw [g_function_indicator_form g (is_match_at α hα) μ]
    have h1 := sq_bound_binary_inequality
      (S := if g.β * Real.exp (iA α * g.η) < μ ∧ μ ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η) then (1 : ℝ) else 0)
      (bounded_by_one_step_function_integral_and_exponential_bounds A α (φ μ)) (by split_ifs <;> simp) (by split_ifs <;> simp) (ramp_lower_bound_by_indicator A α (φ μ))
    have h2 := indicator_difference_bound (hU α hα).1 (hV α hα).1 (hI α hα μ hμ) Iff.rfl
    linarith
  refine le_trans (sum_integral_indicator_bound measurableSet_Ioi
    (fun α μ => (orbit_set_def A α (φ μ) - ((g.interval_indicator_sum (iA α) (commuting_subalgebra_def α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ)
    (fun α => ((((continuous_step_function_integral_and_exponential_bounds A α).measurable.comp h_max_ideal_prop).sub (eval_measurable g _ _)).pow_const 2).div
      measurable_id)
    u (fun α => g.β * Real.exp (iA α * g.η)) v (fun α => g.β * Real.exp (commuting_subalgebra_def α * g.η)) hP₁ hP₂ h_p1_le_q1 hp2_le_q2
    (fun α hα => ⟨hu α hα, (hU α hα).1⟩) (fun α hα => ⟨boolean_component_weight α hα, (hV α hα).1⟩)
    (fun α _ μ hμ => div_nonneg (sq_nonneg _) (le_of_lt hμ)) ?_ ?_) ?_
  · intro α hα μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    refine indicator_sum_to_integral_bound hμ' ?_ rfl
    linarith [existence_special_eigenvector α hα μ hμ', single_term_discrepancy_bounded hx h_valuation_filtration_2 hμ' hα]
  · intro μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    calc ∑ α ∈ Finset.range A, (orbit_set_def A α (φ μ) - ((g.interval_indicator_sum (iA α) (commuting_subalgebra_def α) 0 μ : ℝ≥0) : ℝ)) ^ 2 / μ
        ≤ ∑ α ∈ Finset.range A, ((orbit_set_def A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η) then 1 else 0))) / μ :=
          Finset.sum_le_sum fun α hα =>
            div_le_div_of_nonneg_right (existence_special_eigenvector α (Finset.mem_range.1 hα) μ hμ') hμ'.le
      _ = (∑ α ∈ Finset.range A, (orbit_set_def A α (φ μ) - (if (α : ℝ) + 1 ≤ A * φ μ then 1 else 0)) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η) then 1 else 0))) / μ := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ ((if P₁ ≤ μ ∧ μ ≤ Q₁ then 1 else 0) + (if P₂ ≤ μ ∧ μ ≤ Q₂ then 1 else 0) +
          ∑ α ∈ Finset.range A, ((if u α ≤ μ ∧ μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) +
            (if v α ≤ μ ∧ μ ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η) then 1 else 0))) / μ :=
          div_le_div_of_nonneg_right (by linarith [energy_upper_bound_by_sum (A := A) hx h_valuation_filtration_2 hμ']) hμ'.le
      _ = _ := by
          rw [transform_of_base_orbit, transform_of_base_orbit, add_div, add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun α _ => by rw [transform_of_base_orbit, transform_of_base_orbit, add_div]
  · have hs : ∑ α ∈ Finset.range A, ((Real.log (g.β * Real.exp (iA α * g.η)) - Real.log (u α)) +
        (Real.log (g.β * Real.exp (commuting_subalgebra_def α * g.η)) - Real.log (v α))) ≤ ∑ α ∈ Finset.range A, 2 * g.η :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        have h1 := log_inequality_basic (hu α hα') (by have := g.beta_pos_x; positivity) (hU α hα').2
        have h2 := log_inequality_basic (boolean_component_weight α hα') (by have := g.beta_pos_x; positivity) (hV α hα').2
        linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith

theorem integral_partition_bound (g : Parameters) (hx : ∀ μ, φ μ ∈ Set.Icc 0 1) (h0 : ∀ μ, μ ≤ 0 → φ μ = 0)
    {W : ℝ} (h_w_nonneg : 0 ≤ W) (hW : ∀ μ, 0 < μ → 0 < φ μ → μ ≤ W) (u v : ℕ → ℝ) (commuting_subalgebra_def : ℕ → ℕ)
    (hI : ∀ α < A, ∀ μ, 0 < μ → ((α : ℝ) + 1 ≤ A * φ μ ↔ u α ≤ μ ∧ μ < v α))
    (hV : ∀ α < A, v α ≤ g.β * Real.exp (commuting_subalgebra_def α * g.η)) :
    A * ∫ μ in Set.Ioi (0 : ℝ), φ μ ≤ ∑ α ∈ Finset.range A, g.β * Real.exp (commuting_subalgebra_def α * g.η) + W := by
  refine integral_bound_by_total_length φ (fun μ => (hx μ).1) (fun α => g.β * Real.exp (commuting_subalgebra_def α * g.η))
    (fun α _ => by have := g.beta_pos_x; positivity) h_w_nonneg ?_
  intro μ
  by_cases hμ : 0 < μ
  · have hs := sum_scaled_ramp_minus_indicator_bound A (hx μ)
    rw [Finset.sum_sub_distrib] at hs
    have group_action_jet_smoothness := sum_clamped_linear_ramp_equals_Ax A (hx μ)
    have hb1 : ∑ α ∈ Finset.range A, (if (α : ℝ) + 1 ≤ A * φ μ then (1 : ℝ) else 0) ≤
        ∑ α ∈ Finset.range A,
          (Set.Icc 0 (g.β * Real.exp (commuting_subalgebra_def α * g.η))).indicator (fun _ : ℝ => (1 : ℝ)) μ :=
      Finset.sum_le_sum fun α hα => by
        have hα' := Finset.mem_range.1 hα
        by_cases h1 : (α : ℝ) + 1 ≤ A * φ μ
        · have hmem : μ ∈ Set.Icc 0 (g.β * Real.exp (commuting_subalgebra_def α * g.η)) :=
            ⟨hμ.le, by linarith [hV α hα', ((hI α hα' μ hμ).1 h1).2]⟩
          simp only [if_pos h1, Set.indicator_of_mem hmem, le_refl]
        · rw [if_neg h1]
          exact const_on_Icc_nonneg _ μ
    have hb2 : (if 0 < φ μ ∧ φ μ < 1 then (1 : ℝ) else 0) ≤
        (Set.Icc 0 W).indicator (fun _ : ℝ => (1 : ℝ)) μ := by
      by_cases h1 : 0 < φ μ ∧ φ μ < 1
      · have hmem : μ ∈ Set.Icc 0 W := ⟨hμ.le, hW μ hμ h1.1⟩
        simp only [if_pos h1, Set.indicator_of_mem hmem, le_refl]
      · rw [if_neg h1]
        exact const_on_Icc_nonneg _ μ
    linarith
  · rw [h0 μ (not_lt.1 hμ), mul_zero]
    exact add_nonneg (Finset.sum_nonneg fun α _ => const_on_Icc_nonneg _ μ) (const_on_Icc_nonneg _ μ)

end step_function_integral_and_exponential_bounds
end additive_combinatorics_sieve
