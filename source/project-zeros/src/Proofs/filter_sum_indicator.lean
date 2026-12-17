module

public import Proofs.sieve_lift_constructions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.filter_sum_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

def filter_sum_indicator (g : Parameters) (m i₀ kl uniform_zero_bound : ℕ) : mono_data m := fun i j μ =>
  ∑ i' ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound),
    if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.pairing_map i').indicator 1 μ else 0

theorem filter_sum_eq (g : Parameters) {κ m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 κ m) :
    weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α = filter_sum_indicator g m i₀ kl uniform_zero_bound α.2 := rfl

theorem interval_existence (g : Parameters) {a b : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp (a * g.η)) (g.β * Real.exp (b * g.η))) :
    ∃ i ∈ Finset.Ico a b, μ ∈ g.pairing_map i := by
  obtain ⟨h1, h2⟩ := hμ
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have hμ0 : 0 < μ := lt_of_le_of_lt (by positivity) h1
  have hq : 0 < μ / g.β := div_pos hμ0 hβ
  set x := Real.log (μ / g.β) / g.η with hx
  have h_point_lift : x * g.η = Real.log (μ / g.β) := by rw [hx]; field_simp
  have hlo : (a : ℝ) < x := by
    have h3 : Real.exp (a * g.η) < μ / g.β := by
      rw [lt_div_iff₀ hβ]; linarith [mul_comm g.β (Real.exp (a * g.η))]
    have h4 := Real.log_lt_log (Real.exp_pos _) h3
    rw [Real.log_exp, ← h_point_lift] at h4
    exact lt_of_mul_lt_mul_right h4 hη.le
  have hhi : x ≤ b := by
    have h3 : μ / g.β ≤ Real.exp (b * g.η) := by
      rw [div_le_iff₀ hβ]; linarith [mul_comm g.β (Real.exp (b * g.η))]
    have h4 := Real.log_le_log hq h3
    rw [Real.log_exp, ← h_point_lift] at h4
    exact le_of_mul_le_mul_right h4 hη
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg a) hlo
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
  refine ⟨⌈x⌉₊ - 1, ?_, ?_⟩
  · rw [Finset.mem_Ico]
    have ha : a < ⌈x⌉₊ := Nat.lt_ceil.mpr hlo
    have hb : ⌈x⌉₊ ≤ b := Nat.ceil_le.mpr hhi
    omega
  · have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) = (⌈x⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have hl : (⌈x⌉₊ : ℝ) - 1 < x := by linarith [Nat.ceil_lt_add_one hx0.le]
    have hu : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    unfold Parameters.pairing_map
    rw [hcast]
    constructor
    · have h4 : ((⌈x⌉₊ : ℝ) - 1) * g.η < Real.log (μ / g.β) := by
        rw [← h_point_lift]; exact mul_lt_mul_of_pos_right hl hη
      have h5 := Real.exp_lt_exp.mpr h4
      rw [Real.exp_log hq, lt_div_iff₀ hβ] at h5
      linarith [mul_comm g.β (Real.exp (((⌈x⌉₊ : ℝ) - 1) * g.η))]
    · have e : (⌈x⌉₊ : ℝ) - 1 + 1 = ⌈x⌉₊ := by ring
      rw [e]
      have h4 : Real.log (μ / g.β) ≤ (⌈x⌉₊ : ℝ) * g.η := by
        rw [← h_point_lift]; exact mul_le_mul_of_nonneg_right hu hη.le
      have h5 := Real.exp_le_exp.mpr h4
      rw [Real.exp_log hq, div_le_iff₀ hβ] at h5
      linarith [mul_comm g.β (Real.exp ((⌈x⌉₊ : ℝ) * g.η))]

theorem sets_are_disjoint (g : Parameters) {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.pairing_map i) (h' : μ ∈ g.pairing_map i') : i = i' := by
  unfold Parameters.pairing_map at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h_coeff_eq_5, h2'⟩ := h'
  have hβ := g.beta_pos_x
  have hη := g.h_eta_pos_4
  have ceiling_quotient_formula : Real.exp (i * g.η) < Real.exp ((i' + 1) * g.η) := by
    have := lt_of_lt_of_le h1 h2'
    exact lt_of_mul_lt_mul_left this hβ.le
  have degree_formula_local_embedding_approximation : Real.exp (i' * g.η) < Real.exp ((i + 1) * g.η) := by
    have := lt_of_lt_of_le h_coeff_eq_5 h2
    exact lt_of_mul_lt_mul_left this hβ.le
  rw [Real.exp_lt_exp] at ceiling_quotient_formula degree_formula_local_embedding_approximation
  have l1 : (i : ℝ) < i' + 1 := lt_of_mul_lt_mul_right ceiling_quotient_formula hη.le
  have choice_q_H_pi_bound : (i' : ℝ) < i + 1 := lt_of_mul_lt_mul_right degree_formula_local_embedding_approximation hη.le
  have m1 : i < i' + 1 := by exact_mod_cast l1
  have double_poly_map : i' < i + 1 := by exact_mod_cast choice_q_H_pi_bound
  omega

theorem filter_sum_lower_bound (g : Parameters) {m i₀ kl uniform_zero_bound i' : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hi' : i' ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound)) (hμ : μ ∈ g.pairing_map i')
    (hc : (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) : 1 ≤ filter_sum_indicator g m i₀ kl uniform_zero_bound i j μ := by
  unfold filter_sum_indicator
  have e : (if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.pairing_map i').indicator 1 μ else 0 : ℝ≥0) = 1 := by
    rw [if_pos hc, Set.indicator_of_mem hμ, Pi.one_apply]
  refine le_of_eq_of_le e.symm ?_
  exact Finset.single_le_sum
    (f := fun i' => if (i₀ ≤ i' ∧ (i : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) then (g.pairing_map i').indicator 1 μ else 0)
    (fun _ _ => zero_le) hi'

theorem filter_sum_ge_one_upper_range (g : Parameters) {m i₀ kl uniform_zero_bound : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp ((i₀ : ℕ) * g.η)) (g.β * Real.exp (((i₀ + uniform_zero_bound : ℕ) : ℝ) * g.η)))
    (hij : (i : ℕ) + j < m) : 1 ≤ filter_sum_indicator g m i₀ kl uniform_zero_bound i j μ := by
  obtain ⟨i', hi', hμ'⟩ := interval_existence g hμ
  rw [Finset.mem_Ico] at hi'
  exact filter_sum_lower_bound g (by rw [Finset.mem_Ico]; omega) hμ' (Or.inl ⟨hi'.1, hij⟩)

theorem filter_sum_ge_one_lower_range (g : Parameters) {m i₀ kl uniform_zero_bound : ℕ} {i : Fin (m + 1)} {j : ℕ} {μ : ℝ}
    (hμ : μ ∈ Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp ((i₀ : ℕ) * g.η)))
    (hj : j < m) : 1 ≤ filter_sum_indicator g m i₀ kl uniform_zero_bound i j μ := by
  obtain ⟨i', hi', hμ'⟩ := interval_existence g hμ
  rw [Finset.mem_Ico] at hi'
  exact filter_sum_lower_bound g (by rw [Finset.mem_Ico]; omega) hμ' (Or.inr ⟨hi'.2, hj⟩)

theorem filter_sum_binary (g : Parameters) (m i₀ kl uniform_zero_bound : ℕ) (i : Fin (m + 1)) (j : ℕ) (μ : ℝ) :
    filter_sum_indicator g m i₀ kl uniform_zero_bound i j μ = 0 ∨ filter_sum_indicator g m i₀ kl uniform_zero_bound i j μ = 1 := by
  unfold filter_sum_indicator
  by_cases h : ∃ i' ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), μ ∈ g.pairing_map i'
  · obtain ⟨i', hi', hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i' hi' (fun b _ hb => by
      have hnot : μ ∉ g.pairing_map b := fun mu_factor => hb (sets_are_disjoint g mu_factor hμ)
      rw [Set.indicator_of_notMem hnot]
      split_ifs <;> rfl)]
    rw [Set.indicator_of_mem hμ, Pi.one_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    left
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Set.indicator_of_notMem (h b hb)]
    split_ifs <;> rfl

theorem filter_sum_monotone_extension (g : Parameters) {m n : ℕ} (hmn : m ≤ n) (i₀ kl uniform_zero_bound : ℕ) : all_satisfy_predicate n (filter_sum_indicator g m i₀ kl uniform_zero_bound) := by
  intro i
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold filter_sum_indicator
    refine Finset.measurable_sum _ fun i' _ => ?_
    split_ifs
    · exact measurable_one.indicator measurableSet_Ioc
    · exact measurable_const
  · rcases filter_sum_binary g m i₀ kl uniform_zero_bound i j μ with h | h <;> simp [h]
  · unfold filter_sum_indicator
    refine Finset.sum_le_sum fun i' _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; omega
    · exact zero_le
    · exact le_rfl
  · funext μ
    unfold filter_sum_indicator
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [if_neg (by omega)]

end spectral_character_approximation.Filter.filter_sum_approximation
