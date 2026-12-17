module
public import Proofs.cone_membership_distributivity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.lipschitz_homomorphism_fiber_function

variable {p : ℕ} [Fact p.Prime]

def cone_energy_form (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (μ : ℝ) : ℝ :=
  2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
    ((μ.toNNReal * limiting_density N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2

theorem cone_weight_continuity (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => (limiting_density N ω : ℝ) := by
  rw [Metric.continuous_iff]
  intro ω ε hε
  refine ⟨ε / (N.card + 1), by positivity, fun ω' h => ?_⟩
  rw [Real.dist_eq]
  have hc : (0 : ℝ) ≤ N.card := by positivity
  calc |(limiting_density N ω' : ℝ) - limiting_density N ω| ≤ ∑ v ∈ N, |(ω' v : ℝ) - ω v| := density_lipschitz N ω' ω
    _ ≤ ∑ _v ∈ N, ε / (N.card + 1) := Finset.sum_le_sum fun v _ => by
        have h' := (dist_le_pi_dist ω' ω v).trans_lt h
        rw [NNReal.dist_eq] at h'
        exact h'.le
    _ = N.card * (ε / (N.card + 1)) := by simp
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

theorem cone_energy_measurable (N : Finset (OnePoint (ZMod p))) {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hd : ∀ v, Measurable (d v)) (hc : ∀ v, Measurable (c v)) : Measurable (cone_energy_form N d c) := by
  have hq : Measurable fun μ : ℝ => fun v => d v μ / μ.toNNReal :=
    Measurable.of_eval fun v => by exact (hd v).div measurable_real_toNNReal
  have hs : Measurable fun μ : ℝ => (limiting_density N (fun v => d v μ / μ.toNNReal) : ℝ) :=
    (cone_weight_continuity N).measurable.comp hq
  have hsum : Measurable fun μ : ℝ => ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) :=
    Finset.measurable_sum _ fun v _ =>
      ((hd v).coe_nnreal_real.div_const 2).add (hc v).coe_nnreal_real
  unfold cone_energy_form
  push_cast
  exact (measurable_const.mul (hsum.pow_const 2)).add
    (((measurable_real_toNNReal.coe_nnreal_real.mul hs).pow_const 2).div_const 2)

theorem cone_energy_nonneg (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (μ : ℝ) : 0 ≤ cone_energy_form N d c μ := by
  unfold cone_energy_form
  positivity

theorem cone_energy_upper_bound {N : Finset (OnePoint (ZMod p))} {d c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    {D C μ : ℝ} (hμ : μ ∈ Set.Ico 1 (p : ℝ)) (hD : ∀ v ∈ N, (d v μ : ℝ) ≤ D)
    (hC : ∀ v ∈ N, (c v μ : ℝ) ≤ C) :
    cone_energy_form N d c μ ≤ 2 * (N.card * (D / 2 + C)) ^ 2 + (N.card * D) ^ 2 / 2 := by
  have hμ0 : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    linarith [hμ.1]
  have h1 : ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) ≤ N.card * (D / 2 + C) := by
    have := Finset.sum_le_sum fun v boolean_component_weight => add_le_add (div_le_div_of_nonneg_right (hD v boolean_component_weight) (by norm_num : (0:ℝ) ≤ 2)) (hC v boolean_component_weight)
    simpa [mul_add] using this
  have h2 : ((μ.toNNReal * limiting_density N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ N.card * D := by
    have h3 : μ.toNNReal * limiting_density N (fun v => d v μ / μ.toNNReal) ≤ ∑ v ∈ N, d v μ := by
      calc μ.toNNReal * limiting_density N (fun v => d v μ / μ.toNNReal)
          ≤ μ.toNNReal * ∑ v ∈ N, d v μ / μ.toNNReal := by gcongr; exact density_upper_bound_probabilistic_independence_bounds N _
        _ = ∑ v ∈ N, d v μ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => mul_div_cancel₀ _ hμ0
    calc ((μ.toNNReal * limiting_density N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤ ∑ v ∈ N, (d v μ : ℝ) := by
          exact_mod_cast h3
      _ ≤ ∑ _v ∈ N, D := Finset.sum_le_sum hD
      _ = N.card * D := by simp
  unfold cone_energy_form
  have h0 : 0 ≤ ∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ) := by positivity
  have h4 := pow_le_pow_left₀ h0 h1 2
  have h5 := pow_le_pow_left₀ (NNReal.coe_nonneg _) h2 2
  linarith

theorem cone_energy_integrable {M : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (B : admissible_data_probabilistic_independence_bounds p M) (N : Finset (OnePoint (ZMod p)))
    {d c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hd : ∀ v, measurable_bdd_above_on_Ico p (d v)) (hc : ∀ v, measurable_bdd_above_on_Ico p (c v)) :
    Integrable (cone_energy_form N d c) B.m := by
  choose diophantine_approx_class h_norm_bound_18 using fun v => (hd v).2
  choose integral_valuation_lift h_divisibility_2 using fun v => (hc v).2
  refine Integrable.of_bound (cone_energy_measurable N (fun v => (hd v).1) fun v => (hc v).1).aestronglyMeasurable
    (2 * (N.card * ((∑ v ∈ N, (diophantine_approx_class v : ℝ)) / 2 + ∑ v ∈ N, (integral_valuation_lift v : ℝ))) ^ 2 +
      (N.card * ∑ v ∈ N, (diophantine_approx_class v : ℝ)) ^ 2 / 2) ?_
  filter_upwards [aemeasurable_in_Ico B.measure_complement_zero] with μ hμ
  rw [Real.norm_of_nonneg (cone_energy_nonneg N d c μ)]
  refine cone_energy_upper_bound hμ (fun v boolean_component_weight => ?_) (fun v boolean_component_weight => ?_)
  · calc (d v μ : ℝ) ≤ diophantine_approx_class v := by exact_mod_cast h_norm_bound_18 v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (diophantine_approx_class v : ℝ) := Finset.single_le_sum (f := fun v => (diophantine_approx_class v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) boolean_component_weight
  · calc (c v μ : ℝ) ≤ integral_valuation_lift v := by exact_mod_cast h_divisibility_2 v ⟨μ, hμ, rfl⟩
      _ ≤ ∑ v ∈ N, (integral_valuation_lift v : ℝ) := Finset.single_le_sum (f := fun v => (integral_valuation_lift v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) boolean_component_weight

theorem cone_energy_indicator_decomposition (N : Finset (OnePoint (ZMod p))) {γ : ℝ → ℝ≥0} {I : Set ℝ}
    (hI : γ = I.indicator Real.toNNReal) (ω β : OnePoint (ZMod p) → ℝ≥0) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v μ, γ μ * d v μ = 0) (hc : ∀ v μ, γ μ * c v μ = 0) (μ : ℝ) :
    cone_energy_form N (fun v => ω v • γ + d v) (fun v => β v • γ + c v) μ =
      (2 * ((∑ v ∈ N, (ω v : ℝ)) / 2 + ∑ v ∈ N, (β v : ℝ)) ^ 2 + (limiting_density N ω : ℝ) ^ 2 / 2) *
        (γ μ * γ μ : ℝ) + cone_energy_form N d c μ := by
  by_cases h : γ μ = 0
  · simp [cone_energy_form, h]
  · have moller_character_formula : ∀ v, d v μ = 0 := fun v => (mul_eq_zero.1 (hd v μ)).resolve_left h
    have hc0 : ∀ v, c v μ = 0 := fun v => (mul_eq_zero.1 (hc v μ)).resolve_left h
    have h_card_sum_le_g : γ μ = μ.toNNReal := by
      rw [hI] at h ⊢
      by_cases hm : μ ∈ I
      · exact Set.indicator_of_mem hm _
      · exact absurd (Set.indicator_of_notMem hm _) h
    have hμ0 : μ.toNNReal ≠ 0 := h_card_sum_le_g ▸ h
    have e1 : (fun v => (ω v • γ + d v) μ / μ.toNNReal) = ω := by
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, moller_character_formula, add_zero, h_card_sum_le_g]
      exact mul_div_cancel_right₀ _ hμ0
    have e2 : (fun v => d v μ / μ.toNNReal) = fun _ => 0 := by
      funext v
      simp [moller_character_formula]
    unfold cone_energy_form
    rw [e1, e2, cone_sum_zero_function]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, moller_character_formula, hc0, add_zero, ← h_card_sum_le_g]
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul]
    simp
    ring

end additive_combinatorics_sieve.Cone.cone_energy_and_norm_expansion
