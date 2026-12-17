module

public import Proofs.galois_triple_sum

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace spectral_character_approximation.log_integral_indicator_bounds

open main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def dyadic_indicator (a₀ : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ≥0 := fun d μ =>
  if 0 < μ ∧ (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0

def floor_of_sinf_over_image (E : main_structure_spectral_character_approximation L) (a₀ : ℝ) (f : (L ≃ₐ[ℚ] L) → ℝ → ℝ) : main_structure_spectral_character_approximation.quotient_valid_sections L := fun τ j =>
  ⌊sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j)⌋₊

section Local

variable (E : main_structure_spectral_character_approximation L)

theorem scaled_exp_in_set (j : ℕ) : E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one ∈ E.union_of_sets_for_block j := by
  have hN := E.h_n1_lower_bound
  have h2 : 2 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
  have hmem : (j + 1) * E.N₁ - 2 ∈ E.index_block j := by
    rw [index_block, Finset.mem_Ico, add_mul, one_mul]
    rw [add_mul, one_mul] at h2
    generalize j * E.N₁ = a at *
    omega
  refine Set.mem_iUnion₂.2 ⟨_, hmem, ?_⟩
  have ht : (((j + 1) * E.N₁ - 2 : ℕ) : ℝ) = (j : ℝ) * E.N₁ + E.N₁ - 2 := by
    rw [Nat.cast_sub h2]; push_cast; ring
  have htop : E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one =
      E.g.β * Real.exp (((j : ℝ) * E.N₁ + E.N₁ - 2 + 1) * E.g.η) := by
    simp only [exponential_threshold_diophantine_approximation_main_10, eta_times_n1_minus_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  show _ ∈ Set.Ioc _ _
  rw [htop, ht, Set.mem_Ioc]
  refine ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) E.g.beta_pos_x, le_rfl⟩
  nlinarith [E.g.h_eta_pos_4]

theorem log_ratio_expansion_log_integral_indicator_bounds_2 {a₀ : ℝ} (ha : 0 < a₀) (j : ℕ) :
    Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.eta_times_n1_minus_one := by
  have hβ := E.g.beta_pos_x
  have h1 : 0 < E.g.β * Real.exp (j * E.N₁ * E.g.η) := mul_pos hβ (Real.exp_pos _)
  simp only [exponential_threshold_diophantine_approximation_main_10]
  rw [Real.log_div ha.ne' (mul_pos h1 (Real.exp_pos _)).ne', Real.log_mul h1.ne' (Real.exp_pos _).ne',
    Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

theorem interval_membership_bounds {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.union_of_sets_for_block j) :
    E.exponential_threshold_diophantine_approximation_main_10 j < μ ∧ μ ≤ E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one := by
  obtain ⟨t, ht, hμt⟩ := Set.mem_iUnion₂.1 hμ
  rw [index_block, Finset.mem_Ico] at ht
  have h2n : t + 2 ≤ (j + 1) * E.N₁ := by
    have := ht.2
    generalize (j + 1) * E.N₁ = a at this ⊢
    omega
  have h1 : ((j * E.N₁ : ℕ) : ℝ) ≤ t := by exact_mod_cast ht.1
  have h2 : ((t + 2 : ℕ) : ℝ) ≤ ((j + 1) * E.N₁ : ℕ) := by exact_mod_cast h2n
  push_cast at h1 h2
  have hl : E.g.β * Real.exp (t * E.g.η) < μ := hμt.1
  have hr : μ ≤ E.g.β * Real.exp ((t + 1) * E.g.η) := hμt.2
  have hη := E.g.h_eta_pos_4
  have hβ := E.g.beta_pos_x
  constructor
  · refine lt_of_le_of_lt ?_ hl
    simp only [exponential_threshold_diophantine_approximation_main_10]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le
  · refine hr.trans ?_
    simp only [exponential_threshold_diophantine_approximation_main_10, eta_times_n1_minus_one]
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hβ.le

theorem log_ratio_interval_bounds {a₀ : ℝ} (ha : 0 < a₀) {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.union_of_sets_for_block j) :
    Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ≤ Real.log (a₀ / μ) ∧
      Real.log (a₀ / μ) ≤ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) := by
  obtain ⟨h1, h2⟩ := log_integral_indicator_bounds.interval_membership_bounds E hμ
  have hl : 0 < E.exponential_threshold_diophantine_approximation_main_10 j := mul_pos E.g.beta_pos_x (Real.exp_pos _)
  have hμ0 : 0 < μ := hl.trans h1
  exact ⟨Real.log_le_log (div_pos ha (hμ0.trans_le h2)) (div_le_div_of_nonneg_left ha.le hμ0 h2),
    Real.log_le_log (div_pos ha hμ0) (div_le_div_of_nonneg_left ha.le hl h1.le)⟩


theorem set_index_unique (j : ℕ) : E.union_of_sets_for_block j = Set.Ioc (E.exponential_threshold_diophantine_approximation_main_10 j) (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one) := by
  have hf : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hab)
      E.g.h_eta_pos_4.le)) E.g.beta_pos_x.le
  have key := hf.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have e1 : E.union_of_sets_for_block j = ⋃ i ∈ Set.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1),
      Set.Ioc ((fun t : ℕ => E.g.β * Real.exp (t * E.g.η)) i)
        ((fun t : ℕ => E.g.β * Real.exp (t * E.g.η)) (Order.succ i)) := by
    ext μ
    simp [union_of_sets_for_block, index_block, additive_combinatorics_sieve.Parameters.pairing_map, Order.succ_eq_add_one]
  have h1 : 1 ≤ (j + 1) * E.N₁ :=
    le_trans (by norm_num) (le_trans E.h_n1_lower_bound (Nat.le_mul_of_pos_left _ (Nat.succ_pos j)))
  have c2 : (((j + 1) * E.N₁ - 1 : ℕ) : ℝ) = (j : ℝ) * E.N₁ + E.N₁ - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [e1, key]
  simp only [exponential_threshold_diophantine_approximation_main_10, eta_times_n1_minus_one, c2, Nat.cast_mul]
  congr 1
  rw [mul_assoc E.g.β, ← Real.exp_add]
  congr 2
  ring

theorem set_measurable_partition_fiber_structure (j : ℕ) : MeasurableSet (E.union_of_sets_for_block j) := by
  rw [set_index_unique]; exact measurableSet_Ioc

theorem sequence_E_monotone {i j : ℕ} (h : i ≤ j) : E.exponential_threshold_diophantine_approximation_main_10 i ≤ E.exponential_threshold_diophantine_approximation_main_10 j :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) (Nat.cast_nonneg _)) E.g.h_eta_pos_4.le)) E.g.beta_pos_x.le

theorem intervals_disjoint {j j' : ℕ} {μ : ℝ} (h1 : μ ∈ E.union_of_sets_for_block j) (h2 : μ ∈ E.union_of_sets_for_block j') : j = j' := by
  rw [set_index_unique] at h1 h2
  have hη := E.g.h_eta_pos_4
  have hβ := E.g.beta_pos_x
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have key : ∀ i i', i < i' → E.exponential_threshold_diophantine_approximation_main_10 i * Real.exp E.eta_times_n1_minus_one < E.exponential_threshold_diophantine_approximation_main_10 i' := by
    intro i i' hii
    have : ((i : ℝ) + 1) ≤ i' := by exact_mod_cast hii
    simp only [exponential_threshold_diophantine_approximation_main_10, eta_times_n1_minus_one]
    rw [mul_assoc E.g.β, ← Real.exp_add]
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) hβ
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]
  rcases lt_trichotomy j j' with h | h | h
  · exact absurd (h2.1.trans_le h1.2) (not_lt.2 (key j j' h).le)
  · exact h
  · exact absurd (h1.1.trans_le h2.2) (not_lt.2 (key j' j h).le)

theorem interval_subset_bounded_range {j : ℕ} (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) : E.union_of_sets_for_block j ⊆ Set.Ioc E.g.β (E.exponential_threshold_diophantine_approximation_main_10 E.alg_closure_zmod_p_unitary_approximation_setup) := by
  rw [set_index_unique]
  intro μ hμ
  have hη := E.g.h_eta_pos_4
  have hβ := E.g.beta_pos_x
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have j_not_in_k : (j : ℝ) + 1 ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast hj
  constructor
  · refine lt_of_le_of_lt ?_ hμ.1
    simp only [exponential_threshold_diophantine_approximation_main_10]
    exact le_mul_of_one_le_right hβ.le
      (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hN) hη.le))
  · refine hμ.2.trans ?_
    simp only [exponential_threshold_diophantine_approximation_main_10, eta_times_n1_minus_one]
    rw [mul_assoc E.g.β, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 j_not_in_k) hN) hη.le]

theorem log_ratio_expansion_log_integral_indicator_bounds_3 {a₀ : ℝ} (ha : 0 < a₀) (j : ℕ) :
    Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η := by
  simp only [exponential_threshold_diophantine_approximation_main_10]
  rw [Real.log_div ha.ne' (mul_pos E.g.beta_pos_x (Real.exp_pos _)).ne',
    Real.log_mul E.g.beta_pos_x.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem index_uniqueness_by_log_interval {a₀ : ℝ} (ha : 0 < a₀) {j j' : ℕ} {v : ℝ}
    (h1 : Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ≤ v) (h2 : v ≤ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j))
    (h_coeff_eq_5 : Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j' * Real.exp E.eta_times_n1_minus_one)) ≤ v) (h2' : v ≤ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j')) :
    j = j' := by
  rw [log_integral_indicator_bounds.log_ratio_expansion_log_integral_indicator_bounds_2 E ha] at h1 h_coeff_eq_5
  rw [log_integral_indicator_bounds.log_ratio_expansion_log_integral_indicator_bounds_3 E ha] at h2 h2'
  have hη := E.g.h_eta_pos_4
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hL : E.eta_times_n1_minus_one = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
  rcases lt_trichotomy j j' with h | h | h
  · exfalso
    have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]
  · exact h
  · exfalso
    have : (j' : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 this) hN) hη.le]

theorem f_constant_on_log_interval {a₀ : ℝ} (ha : 0 < a₀) {s : Finset ℝ} {f : ℝ → ℝ}
    (hf : ∀ u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → f u = f u') {j : ℕ}
    (boolean_component_weight : ∀ v ∈ s, v < Real.log (a₀ / (E.exponential_threshold_diophantine_approximation_main_10 j * Real.exp E.eta_times_n1_minus_one)) ∨ Real.log (a₀ / E.exponential_threshold_diophantine_approximation_main_10 j) < v)
    {μ : ℝ} (hμ : μ ∈ E.union_of_sets_for_block j) :
    ∀ μ' ∈ E.union_of_sets_for_block j, f (Real.log (a₀ / μ')) = f (Real.log (a₀ / μ)) := by
  intro μ' hμ'
  have sl2_triple_module_conversion := log_integral_indicator_bounds.log_ratio_interval_bounds E ha hμ
  have etale_lifting := log_integral_indicator_bounds.log_ratio_interval_bounds E ha hμ'
  apply hf
  intro v hvs
  rcases boolean_component_weight v hvs with h1 | h1
  · exact Or.inl (lt_min (by linarith [etale_lifting.1]) (by linarith [sl2_triple_module_conversion.1]))
  · exact Or.inr (max_lt (by linarith [etale_lifting.2]) (by linarith [sl2_triple_module_conversion.2]))

theorem eval_indicator_formula_in_block (f : quotient_valid_sections L) (τ : L ≃ₐ[ℚ] L) (d : ℕ) {j₀ : ℕ} (sieve_bound : j₀ < E.alg_closure_zmod_p_unitary_approximation_setup) {μ : ℝ}
    (hμ : μ ∈ E.union_of_sets_for_block j₀) : (E.mk_word f τ d μ : ℝ) = if d < f τ j₀ then 1 else 0 := by
  unfold mk_word
  rw [Finset.sum_eq_single j₀]
  · by_cases hd : d < f τ j₀ <;> simp [hd, Set.indicator_apply, hμ]
  · intro j _ kernel_nonzero_2
    have : μ ∉ E.union_of_sets_for_block j := fun h' => kernel_nonzero_2 (log_integral_indicator_bounds.intervals_disjoint E h' hμ)
    by_cases hd : d < f τ j <;> simp [hd, Set.indicator_apply, this]
  · intro h'
    exact absurd (Finset.mem_range.2 sieve_bound) h'

theorem eval_zero_outside_all_blocks (f : quotient_valid_sections L) (τ : L ≃ₐ[ℚ] L) (d : ℕ) {μ : ℝ}
    (hμ : ∀ j < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∉ E.union_of_sets_for_block j) : (E.mk_word f τ d μ : ℝ) = 0 := by
  unfold mk_word
  rw [Finset.sum_eq_zero fun j hj => by
    by_cases hd : d < f τ j <;> simp [hd, Set.indicator_apply, hμ j (Finset.mem_range.1 hj)]]
  simp

theorem sum_indicator_le_m (m M : ℕ) :
    ∑ d ∈ Finset.range m, (if (d : ℝ) < M then (1 : ℝ) else 0) ≤ M := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.range m).filter (fun d : ℕ => (d : ℝ) < M) ⊆ Finset.range M := by
    intro d hd
    exact Finset.mem_range.2 (by exact_mod_cast (Finset.mem_filter.1 hd).2)
  exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range M).le

theorem integrable_product_over_mu_log_integral_indicator_bounds {β X : ℝ} (hβ : 0 < β) {φ ψ : ℝ → ℝ}
    (hφ : AEStronglyMeasurable φ (volume.restrict (Set.Ioi 0)))
    (hψ : AEStronglyMeasurable ψ (volume.restrict (Set.Ioi 0)))
    (hφ1 : ∀ μ, |φ μ| ≤ 1) (h_cont_diff_local_inverse : ∀ μ, |ψ μ| ≤ 1) (hs : ∀ μ, φ μ ≠ 0 → β < μ ∧ μ ≤ X) :
    IntegrableOn (fun μ => φ μ * ψ μ / μ) (Set.Ioi 0) := by
  have hm : AEStronglyMeasurable (fun μ => φ μ * ψ μ / μ) (volume.restrict (Set.Ioi 0)) :=
    ((hφ.aemeasurable.mul hψ.aemeasurable).div aemeasurable_id).aestronglyMeasurable
  have hG : Integrable ((Set.Ioc β X).indicator fun _ => 1 / β) (volume.restrict (Set.Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Ioc_lt_top).ne
  refine Integrable.mono' hG hm (ae_restrict_of_forall_mem measurableSet_Ioi fun μ (hμ : 0 < μ) => ?_)
  by_cases hz : φ μ = 0
  · rw [hz, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => (one_div_pos.2 hβ).le) _
  · obtain ⟨hl, hr⟩ := hs μ hz
    rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨hl, hr⟩), Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hμ]
    calc |φ μ| * |ψ μ| / μ ≤ 1 / μ :=
          div_le_div_of_nonneg_right (by nlinarith [hφ1 μ, h_cont_diff_local_inverse μ, abs_nonneg (φ μ), abs_nonneg (ψ μ)]) hμ.le
      _ ≤ 1 / β := one_div_le_one_div_of_le hβ hl.le

theorem integral_indicator_over_mu_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ μ in Set.Ioi 0, (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ = Real.log (b / a) := by
  have e : (fun μ : ℝ => (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ) =
      (Set.Ioc a b).indicator (fun μ => μ⁻¹) := by
    ext μ
    by_cases hμ : μ ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ, Pi.one_apply, one_mul, one_div]
    · rw [Set.indicator_apply, if_neg hμ, Set.indicator_apply, if_neg hμ, zero_mul, zero_div]
  have hsub : Set.Ioc a b ⊆ Set.Ioi 0 := by
    intro x hx
    exact ha.trans hx.1
  rw [e, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 hsub,
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

theorem integrable_indicator_over_mu {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun μ => (Set.Ioc a b).indicator (1 : ℝ → ℝ) μ * 1 / μ) (Set.Ioi 0) :=
  integrable_product_over_mu_log_integral_indicator_bounds (X := b) ha (measurable_one.indicator measurableSet_Ioc).aestronglyMeasurable
    aestronglyMeasurable_const
    (fun μ => by by_cases hμ : μ ∈ Set.Ioc a b <;> simp [Set.indicator_apply, hμ])
    (fun μ => by simp)
    (fun μ kernel_nonzero_2 => by have := Set.mem_of_indicator_ne_zero kernel_nonzero_2; exact this)

theorem pairing_as_sum_of_squares (m : ℕ) (a b : bounded_measurable_function L)
    (h_idempotent_9 : ∀ τ d, IntegrableOn (fun μ => (a τ d μ : ℝ) * a τ d μ / μ) (Set.Ioi 0))
    (h_place_height : ∀ τ d, IntegrableOn (fun μ => (b τ d μ : ℝ) * b τ d μ / μ) (Set.Ioi 0))
    (hab : ∀ τ d, IntegrableOn (fun μ => (a τ d μ : ℝ) * b τ d μ / μ) (Set.Ioi 0)) :
    energy_form m a b = ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0, ((a τ d μ : ℝ) - b τ d μ) ^ 2 / μ := by
  unfold energy_form automorphism_family_distance additive_combinatorics_sieve.weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show (fun μ => ((a τ d μ : ℝ) - b τ d μ) ^ 2 / μ) = fun μ =>
      ((a τ d μ : ℝ) * a τ d μ / μ + (b τ d μ : ℝ) * b τ d μ / μ) - 2 * ((a τ d μ : ℝ) * b τ d μ / μ) from
    funext fun μ => by ring]
  rw [integral_sub, integral_add, integral_const_mul]
  all_goals first
    | exact (h_idempotent_9 τ d).add (h_place_height τ d)
    | exact (hab τ d).const_mul 2
    | exact h_idempotent_9 τ d
    | exact h_place_height τ d

end Local

theorem eval_indicator_log_formula {a₀ : ℝ} {f : ℝ → ℝ} {d : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    (dyadic_indicator a₀ f d μ : ℝ) = if (d : ℝ) < f (Real.log (a₀ / μ)) then 1 else 0 := by
  unfold dyadic_indicator
  by_cases hd : (d : ℝ) < f (Real.log (a₀ / μ))
  · rw [if_pos ⟨hμ, hd⟩, if_pos hd, NNReal.coe_one]
  · rw [if_neg (fun h => hd h.2), if_neg hd, NNReal.coe_zero]

theorem block_sum_bounded_by_f_value {E : main_structure_spectral_character_approximation L} {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hf : ∀ τ u, 0 ≤ f τ u) (τ : L ≃ₐ[ℚ] L) {j : ℕ}
    {μ : ℝ} (hμ : μ ∈ E.union_of_sets_for_block j) : (floor_of_sinf_over_image E a₀ f τ j : ℝ) ≤ f τ (Real.log (a₀ / μ)) := by
  unfold floor_of_sinf_over_image
  have h0 : 0 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j) :=
    Real.sInf_nonneg (by rintro _ ⟨ν, _, rfl⟩; exact hf _ _)
  refine le_trans (Nat.floor_le h0) (csInf_le ⟨0, ?_⟩ ⟨μ, hμ, rfl⟩)
  rintro _ ⟨ν, _, rfl⟩
  exact hf _ _


theorem block_sum_eq_f_value {E : main_structure_spectral_character_approximation L} {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (logHeight_nat_bound : ∀ τ u, ∃ m : ℕ, f τ u = m) {τ : L ≃ₐ[ℚ] L}
    {j : ℕ} {μ : ℝ} (hμ : μ ∈ E.union_of_sets_for_block j)
    (hc : ∀ μ' ∈ E.union_of_sets_for_block j, f τ (Real.log (a₀ / μ')) = f τ (Real.log (a₀ / μ))) :
    (floor_of_sinf_over_image E a₀ f τ j : ℝ) = f τ (Real.log (a₀ / μ)) := by
  have h_zero_locus_prop : (fun μ => f τ (Real.log (a₀ / μ))) '' E.union_of_sets_for_block j = {f τ (Real.log (a₀ / μ))} := by
    ext x
    constructor
    · rintro ⟨μ', hμ', rfl⟩
      exact hc μ' hμ'
    · rintro rfl
      exact ⟨μ, hμ, rfl⟩
  obtain ⟨m, hm⟩ := logHeight_nat_bound τ (Real.log (a₀ / μ))
  unfold floor_of_sinf_over_image
  rw [h_zero_locus_prop, csInf_singleton, hm, Nat.floor_natCast]

end spectral_character_approximation.log_integral_indicator_bounds
