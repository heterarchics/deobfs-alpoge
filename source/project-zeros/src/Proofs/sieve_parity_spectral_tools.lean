module

public import Proofs.scaled_threshold_indicator_defs
public import Proofs.zmod_sieve_equidistribution

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools

open spectral_character_approximation.canonical_submodule_pair

variable {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {k₀ k₁ : ℤ}


private theorem monotone_map_preserves_property_monotone_map_inequalities {Q : grid_function_type} (hQ : Q.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {F : ℝ≥0 → ℝ≥0} (hF : Monotone F) (h0 : F 0 = 0)
    (h1 : ∀ x, x ≤ 1 → F x ≤ 1) : grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => F (Q j k)) m k₀ k₁ := by
  obtain ⟨ha, hle, hz, hs⟩ := hQ
  refine ⟨fun k => hF.comp_antitone (ha k), fun j k => h1 _ (hle j k), fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [hz j k hj, h0]
  · exact hs j k fun h => kernel_nonzero_2 (by simp only [h, h0])

theorem sum_type_sieve_parity_and_spectral_tools {P : σ → grid_function_type} (hP : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (x : σ ⊕ σ) : (sum_elim_scaled_pair_sieve_parity_and_spectral_tools P x).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  cases x with
  | inl a =>
    refine monotone_map_preserves_property_monotone_map_inequalities (F := fun t => 2 * min t (1 / 2)) (hP a) ?_ (by simp) ?_
    · intro s t hst
      exact mul_le_mul_right (min_le_min_right _ hst) _
    · intro t _
      calc 2 * min t (1 / 2) ≤ 2 * (1 / 2) := mul_le_mul_right (min_le_right _ _) _
        _ = 1 := by norm_num
  | inr a =>
    refine monotone_map_preserves_property_monotone_map_inequalities (F := fun t => 2 * (t - 1 / 2)) (hP a) ?_ (by simp) ?_
    · intro s t hst
      exact mul_le_mul_right (tsub_le_tsub_right hst _) _
    · intro t ht
      calc 2 * (t - 1 / 2) ≤ 2 * (1 - 1 / 2) := mul_le_mul_right (tsub_le_tsub_right ht _) _
        _ = 1 := by
          rw [show (1 : ℝ≥0) - 1 / 2 = 1 / 2 by
            rw [tsub_eq_iff_eq_add_of_le (by norm_num)]; norm_num]
          norm_num

theorem product_fin (h₀ : ℕ) {P : σ → grid_function_type} (hP : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (x : σ × Fin (2 ^ h₀)) :
    (min_scaled_offset_function h₀ P x).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  refine monotone_map_preserves_property_monotone_map_inequalities (F := fun t => min 1 ((2 : ℝ≥0) ^ h₀ * t - ((x.2 : ℕ) : ℝ≥0))) (hP x.1) ?_ (by simp)
    (fun _ _ => min_le_left _ _)
  intro s t hst
  exact min_le_min_left _ (tsub_le_tsub_right (mul_le_mul_right hst _) _)

theorem product_fin_variant (h₀ : ℕ) {P : σ → grid_function_type} (hP : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (x : σ × Fin (2 ^ h₀)) :
    (binary_threshold_indicator h₀ P x).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ := by
  refine monotone_map_preserves_property_monotone_map_inequalities (F := fun t => if ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * t then 1 else 0) (hP x.1) ?_ ?_ ?_
  · intro s t hst
    dsimp only
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | skip
    exact absurd (h1.trans (mul_le_mul_right hst _)) h2
  · simp only [mul_zero]
    split_ifs with h
    · exact absurd h (not_le.2 (by positivity))
    · rfl
  · intro t _
    split_ifs <;> simp

theorem lower_bound_le_upper_bound_sieve_parity_and_spectral_tools (h₀ : ℕ) (P : σ → grid_function_type) (x : σ × Fin (2 ^ h₀)) (j : ℕ) (k : ℤ) :
    binary_threshold_indicator h₀ P x j k ≤ min_scaled_offset_function h₀ P x j k := by
  unfold binary_threshold_indicator min_scaled_offset_function
  split_ifs with h
  · refine le_min le_rfl ?_
    rw [le_tsub_iff_right (le_trans (by simp) h)]
    rwa [add_comm]
  · exact bot_le

private theorem sum_min_one_eq_min (y : ℝ≥0) (N : ℕ) :
    ∑ l ∈ Finset.range N, ((min 1 (y - (l : ℝ≥0)) : ℝ≥0) : ℝ) = min (y : ℝ) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, NNReal.coe_min, NNReal.coe_sub_def]
    have hy := y.2
    push_cast
    simp only [min_def, max_def]
    split_ifs <;> linarith

private theorem sum_indicator_eq_floor_min (y : ℝ≥0) (N : ℕ) :
    ∑ l ∈ Finset.range N, (((if (l : ℝ≥0) + 1 ≤ y then 1 else 0 : ℝ≥0)) : ℝ) = ((min ⌊y⌋₊ N : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : (N : ℝ≥0) + 1 ≤ y
    · have hN : N + 1 ≤ ⌊y⌋₊ := (Nat.le_floor_iff bot_le).2 (by exact_mod_cast h)
      simp only [h, ↓reduceIte]
      rw [min_eq_right (by omega), min_eq_right hN]
      push_cast; ring
    · have hN : ⌊y⌋₊ < N + 1 := by
        rw [Nat.floor_lt bot_le]; push_cast; exact not_le.1 h
      simp only [h, ↓reduceIte]
      rw [min_eq_left (by omega), min_eq_left (by omega)]
      simp

private theorem sum_eq_scaled (h₀ : ℕ) (P : σ → grid_function_type) (α : σ) (j : ℕ) (k : ℤ) (hP : P α j k ≤ 1) :
    ∑ l : Fin (2 ^ h₀), (min_scaled_offset_function h₀ P (α, l) j k : ℝ) = 2 ^ h₀ * (P α j k : ℝ) := by
  have e := Fin.sum_univ_eq_sum_range
    (fun l => ((min 1 ((2 : ℝ≥0) ^ h₀ * P α j k - (l : ℝ≥0)) : ℝ≥0) : ℝ)) (2 ^ h₀)
  simp only [min_scaled_offset_function]
  rw [e, sum_min_one_eq_min, min_eq_left]
  · push_cast; ring
  · have h1 : (P α j k : ℝ) ≤ 1 := by exact_mod_cast hP
    push_cast
    nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) h₀]

private theorem difference_sum_bounded_by_one (h₀ : ℕ) (P : σ → grid_function_type) (α : σ) (j : ℕ) (k : ℤ) :
    ∑ l : Fin (2 ^ h₀), ((min_scaled_offset_function h₀ P (α, l) j k : ℝ) - binary_threshold_indicator h₀ P (α, l) j k) ≤ 1 := by
  have e1 := Fin.sum_univ_eq_sum_range
    (fun l => ((min 1 ((2 : ℝ≥0) ^ h₀ * P α j k - (l : ℝ≥0)) : ℝ≥0) : ℝ)) (2 ^ h₀)
  have e2 := Fin.sum_univ_eq_sum_range
    (fun l => (((if (l : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * P α j k then 1 else 0 : ℝ≥0)) : ℝ)) (2 ^ h₀)
  rw [Finset.sum_sub_distrib]
  simp only [min_scaled_offset_function, binary_threshold_indicator]
  rw [e1, e2, sum_min_one_eq_min, sum_indicator_eq_floor_min]
  set y : ℝ≥0 := (2 : ℝ≥0) ^ h₀ * P α j k
  have hy : (y : ℝ) < ⌊y⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one y
  push_cast
  simp only [min_def]
  split_ifs <;> linarith

private theorem wt_expansion (h₀ : ℕ) (Q : σ × Fin (2 ^ h₀) → grid_function_type) (α : σ) (η : ℝ) :
    ∑ l : Fin (2 ^ h₀), grid_function_type.wt (Q (α, l)) η m k₀ k₁ = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁,
      (∑ l : Fin (2 ^ h₀), (Q (α, l) j k : ℝ)) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
  simp only [grid_function_type.wt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]

private theorem sum_counts_equals_e (η : ℝ) (hk : k₀ ≤ k₁) :
    ∑ k ∈ Finset.Ico k₀ k₁, (Real.exp ((k + 1) * η) - Real.exp (k * η)) =
      Real.exp (k₁ * η) - Real.exp (k₀ * η) := by
  induction k₁, hk using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    rw [show Finset.Ico k₀ (n + 1) = insert n (Finset.Ico k₀ n) by ext; simp; omega,
      Finset.sum_insert (by simp), ih]
    push_cast
    ring

theorem wt_sum_eq_scaled_wt (h₀ : ℕ) {P : σ → grid_function_type} (hP : ∀ α j k, P α j k ≤ 1) (η : ℝ) (α : σ) :
    ∑ l : Fin (2 ^ h₀), grid_function_type.wt (min_scaled_offset_function h₀ P (α, l)) η m k₀ k₁ = 2 ^ h₀ * grid_function_type.wt (P α) η m k₀ k₁ := by
  rw [wt_expansion h₀ (min_scaled_offset_function h₀ P) α η]
  simp only [grid_function_type.wt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [sum_eq_scaled h₀ P α j k (hP α j k)]
  ring

theorem wt_difference_bound (h₀ : ℕ) {P : σ → grid_function_type} (hP : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {η : ℝ} (hη : 0 ≤ η)
    (hk : k₀ ≤ k₁) (α : σ) :
    ∑ l : Fin (2 ^ h₀), grid_function_type.wt (min_scaled_offset_function h₀ P (α, l)) η m k₀ k₁ -
        ∑ l : Fin (2 ^ h₀), grid_function_type.wt (binary_threshold_indicator h₀ P (α, l)) η m k₀ k₁ ≤
      m * (Real.exp (k₁ * η) - Real.exp (k₀ * η)) := by
  rw [wt_expansion h₀ (min_scaled_offset_function h₀ P) α η, wt_expansion h₀ (binary_threshold_indicator h₀ P) α η, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁, (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← sub_mul, ← Finset.sum_sub_distrib]
        refine mul_le_of_le_one_left (sub_nonneg.2 (Real.exp_le_exp.2 ?_)) (difference_sum_bounded_by_one h₀ P α j k)
        nlinarith
    _ = m * (Real.exp (k₁ * η) - Real.exp (k₀ * η)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_counts_equals_e η hk]

private theorem eval_measurable (Q : grid_function_type) (h η : ℝ) (j : ℕ) :
    Measurable fun μ => ((Q.iterative_join h η j μ : ℝ≥0) : ℝ) := by
  unfold grid_function_type.iterative_join
  refine Measurable.coe_nnreal_real (Measurable.ite measurableSet_Ioi ?_ measurable_const)
  exact (measurable_from_top (f := fun z : ℤ => Q j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

private theorem S_bounded_by_one {Q : grid_function_type} (hQ : ∀ j k, Q j k ≤ 1) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    (Q.iterative_join h η j μ : ℝ) ≤ 1 := by
  unfold grid_function_type.iterative_join
  split_ifs
  · exact_mod_cast hQ _ _
  · simp

private theorem zero_if_all_zero {Q : grid_function_type} {j : ℕ} (hQ : ∀ k, Q j k = 0) (h η μ : ℝ) : Q.iterative_join h η j μ = 0 := by
  unfold grid_function_type.iterative_join
  split_ifs
  · exact hQ _
  · rfl

private theorem support_in_Ioc {Q : grid_function_type} (hs : ∀ j k, Q j k ≠ 0 → k₀ ≤ k ∧ k < k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) {j : ℕ} {μ : ℝ} (kernel_nonzero_2 : Q.iterative_join h η j μ ≠ 0) :
    μ ∈ Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (k₁ * η)) := by
  unfold grid_function_type.iterative_join at kernel_nonzero_2
  by_cases hμ : 0 < μ
  swap
  · simp only [hμ, ↓reduceIte] at kernel_nonzero_2
    exact absurd rfl kernel_nonzero_2
  simp only [hμ, ↓reduceIte] at kernel_nonzero_2
  obtain ⟨h1, h2⟩ := hs _ _ kernel_nonzero_2
  have obtain_component : 0 < μ / h := div_pos hμ hh
  have height_eq_one_when_in_ring : (k₀ : ℝ) < Real.log (μ / h) / η := Int.lt_ceil.1 (by omega)
  have height_of_pair_u_one : Real.log (μ / h) / η ≤ k₁ := Int.ceil_le.1 (by omega)
  rw [lt_div_iff₀ hη] at height_eq_one_when_in_ring
  rw [div_le_iff₀ hη] at height_of_pair_u_one
  have e1 := Real.exp_lt_exp.2 height_eq_one_when_in_ring
  have e2 := Real.exp_le_exp.2 height_of_pair_u_one
  rw [Real.exp_log obtain_component, lt_div_iff₀ hh] at e1
  rw [Real.exp_log obtain_component, div_le_iff₀ hh] at e2
  exact ⟨by rw [mul_comm]; exact e1, by rw [mul_comm]; exact e2⟩

private theorem indicator_inv_integrable {c d : ℝ} (hc : 0 < c) :
    Integrable (Set.indicator (Set.Ioc c d) fun μ : ℝ => μ⁻¹) := by
  have hg : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc c d) :=
    ((continuousOn_inv₀.mono fun x hx => Set.mem_compl_singleton_iff.2
      (ne_of_gt (hc.trans_le hx.1))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  exact (integrable_indicator_iff measurableSet_Ioc).2 hg

private theorem dominated_integrability {F : ℝ → ℝ} {c d : ℝ} (hc : 0 < c) (hF : Measurable F)
    (hb : ∀ μ, 0 < μ → |F μ| ≤ Set.indicator (Set.Ioc c d) (fun μ => μ⁻¹) μ) :
    IntegrableOn F (Set.Ioi 0) := by
  refine Integrable.mono' (indicator_inv_integrable (d := d) hc).integrableOn hF.aestronglyMeasurable ?_
  exact (ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall fun μ hμ => by simpa [Real.norm_eq_abs] using hb μ hμ)

private theorem integral_interval_indicator {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d) :
    ∫ μ in Set.Ioi 0, Set.indicator (Set.Ioc c d) (fun μ : ℝ => μ⁻¹) μ = Real.log (d / c) := by
  rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (show Set.Ioc c d ⊆ Set.Ioi 0 from fun x hx => hc.trans hx.1),
    ← intervalIntegral.integral_of_le hcd, integral_inv_of_pos hc (hc.trans_le hcd)]

private theorem chi_squared_decomposition {n : ℕ} {a b : ℕ → ℝ → ℝ≥0}
    (h_idempotent_9 : ∀ j, IntegrableOn (fun μ => (a j μ : ℝ) * a j μ / μ) (Set.Ioi 0))
    (h_place_height : ∀ j, IntegrableOn (fun μ => (b j μ : ℝ) * b j μ / μ) (Set.Ioi 0))
    (hab : ∀ j, IntegrableOn (fun μ => (a j μ : ℝ) * b j μ / μ) (Set.Ioi 0)) :
    zmod_equidistribution_main.energy_difference n a b = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi 0, ((a j μ : ℝ) - b j μ) ^ 2 / μ := by
  unfold zmod_equidistribution_main.energy_difference additive_combinatorics_sieve.weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_add (h_idempotent_9 j) (h_place_height j), ← integral_const_mul, ← integral_sub]
  · congr 1; ext μ; ring
  · exact (h_idempotent_9 j).add (h_place_height j)
  · exact (hab j).const_mul 2

private theorem bounded_indicator_bound {Q Q' : grid_function_type} (hQ : Q.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (hQ' : Q'.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) (j : ℕ) {μ : ℝ} (hμ : 0 < μ) (F : ℝ → ℝ → ℝ)
    (hF : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |F s t| ≤ 1) (hF0 : F 0 0 = 0) :
    |F (Q.iterative_join h η j μ) (Q'.iterative_join h η j μ) / μ| ≤
      Set.indicator (Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (k₁ * η))) (fun μ => μ⁻¹) μ := by
  by_cases hm : μ ∈ Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (k₁ * η))
  · rw [Set.indicator_of_mem hm, abs_div, abs_of_pos hμ, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hμ.le) (hF _ _ (NNReal.coe_nonneg _)
      (S_bounded_by_one hQ.2.1 h η j μ) (NNReal.coe_nonneg _) (S_bounded_by_one hQ'.2.1 h η j μ))
  · have h1 : Q.iterative_join h η j μ = 0 := by_contra fun kernel_nonzero_2 => hm (support_in_Ioc hQ.2.2.2 hh hη kernel_nonzero_2)
    have h2 : Q'.iterative_join h η j μ = 0 := by_contra fun kernel_nonzero_2 => hm (support_in_Ioc hQ'.2.2.2 hh hη kernel_nonzero_2)
    rw [Set.indicator_of_notMem hm, h1, h2]
    simp [hF0]

theorem sum_chi_squared_bound (n h₀ : ℕ) {P : σ → grid_function_type} (hP : ∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) {h η : ℝ} (hh : 0 < h)
    (hη : 0 < η) (hk : k₀ ≤ k₁) (α : σ) :
    ∑ l : Fin (2 ^ h₀), zmod_equidistribution_main.energy_difference n (approx_bound_fn h η (min_scaled_offset_function h₀ P) (α, l)) (approx_bound_fn h η (binary_threshold_indicator h₀ P) (α, l)) ≤
      m * ((k₁ - k₀ : ℤ) * η) := by
  have hc : 0 < h * Real.exp (k₀ * η) := mul_pos hh (Real.exp_pos _)
  have hcd : h * Real.exp (k₀ * η) ≤ h * Real.exp (k₁ * η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hη.le))
      hh.le
  have hS := fun l : Fin (2 ^ h₀) => product_fin h₀ hP (α, l)
  have hR := fun l : Fin (2 ^ h₀) => product_fin_variant h₀ hP (α, l)
  have hint : ∀ Q Q' : grid_function_type, Q.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ → Q'.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ → ∀ j,
      IntegrableOn (fun μ => (Q.iterative_join h η j μ : ℝ) * Q'.iterative_join h η j μ / μ) (Set.Ioi 0) :=
    fun Q Q' hQ hQ' j => dominated_integrability hc
      (((eval_measurable Q h η j).mul (eval_measurable Q' h η j)).div measurable_id)
      fun μ hμ => bounded_indicator_bound hQ hQ' hh hη j hμ (fun s t => s * t)
        (fun s t hs hs1 ht height_eq_one_when_in_ring => by rw [abs_of_nonneg (mul_nonneg hs ht)]; nlinarith) (by simp)
  have hsq : ∀ Q Q' : grid_function_type, Q.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ → Q'.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁ → ∀ j,
      IntegrableOn (fun μ => ((Q.iterative_join h η j μ : ℝ) - Q'.iterative_join h η j μ) ^ 2 / μ) (Set.Ioi 0) :=
    fun Q Q' hQ hQ' j => dominated_integrability hc
      ((((eval_measurable Q h η j).sub (eval_measurable Q' h η j)).pow_const 2).div measurable_id)
      fun μ hμ => bounded_indicator_bound hQ hQ' hh hη j hμ (fun s t => (s - t) ^ 2)
        (fun s t hs hs1 ht height_eq_one_when_in_ring => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) (by simp)
  have hL : Real.log (h * Real.exp (k₁ * η) / (h * Real.exp (k₀ * η))) = ((k₁ - k₀ : ℤ) : ℝ) * η := by
    rw [mul_div_mul_left _ _ hh.ne', ← Real.exp_sub, Real.log_exp]
    push_cast
    ring
  calc ∑ l : Fin (2 ^ h₀), zmod_equidistribution_main.energy_difference n (approx_bound_fn h η (min_scaled_offset_function h₀ P) (α, l)) (approx_bound_fn h η (binary_threshold_indicator h₀ P) (α, l))
      = ∑ l : Fin (2 ^ h₀), ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi 0,
          ((approx_bound_fn h η (min_scaled_offset_function h₀ P) (α, l) j μ : ℝ) - approx_bound_fn h η (binary_threshold_indicator h₀ P) (α, l) j μ) ^ 2 / μ :=
        Finset.sum_congr rfl fun l _ => chi_squared_decomposition
          (hint (min_scaled_offset_function h₀ P (α, l)) (min_scaled_offset_function h₀ P (α, l)) (hS l) (hS l))
          (hint (binary_threshold_indicator h₀ P (α, l)) (binary_threshold_indicator h₀ P (α, l)) (hR l) (hR l))
          (hint (min_scaled_offset_function h₀ P (α, l)) (binary_threshold_indicator h₀ P (α, l)) (hS l) (hR l))
    _ = ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi 0, ∑ l : Fin (2 ^ h₀),
          ((approx_bound_fn h η (min_scaled_offset_function h₀ P) (α, l) j μ : ℝ) - approx_bound_fn h η (binary_threshold_indicator h₀ P) (α, l) j μ) ^ 2 / μ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum]
        exact fun l _ => hsq (min_scaled_offset_function h₀ P (α, l)) (binary_threshold_indicator h₀ P (α, l)) (hS l) (hR l) j
    _ ≤ ∑ j ∈ Finset.range n, (if j < m then ((k₁ - k₀ : ℤ) : ℝ) * η else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with hj
        · rw [← hL, ← integral_interval_indicator hc hcd]
          refine setIntegral_mono_on (integrable_finsetSum _ fun l _ =>
            hsq (min_scaled_offset_function h₀ P (α, l)) (binary_threshold_indicator h₀ P (α, l)) (hS l) (hR l) j)
            (indicator_inv_integrable hc).integrableOn measurableSet_Ioi fun μ hμ => ?_
          have hμ' : 0 < μ := hμ
          by_cases hm : μ ∈ Set.Ioc (h * Real.exp (k₀ * η)) (h * Real.exp (k₁ * η))
          · rw [Set.indicator_of_mem hm, ← Finset.sum_div, div_eq_mul_inv]
            refine mul_le_of_le_one_left (inv_nonneg.2 hμ'.le) ?_
            set log_ratio_bound_3 : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with h_eq_mu
            have ev : ∀ Q : grid_function_type, Q.iterative_join h η j μ = Q j log_ratio_bound_3 := fun Q => by
              simp only [grid_function_type.iterative_join, hμ', ↓reduceIte, log_ratio_bound_3]
            calc ∑ l : Fin (2 ^ h₀),
                  ((approx_bound_fn h η (min_scaled_offset_function h₀ P) (α, l) j μ : ℝ) - approx_bound_fn h η (binary_threshold_indicator h₀ P) (α, l) j μ) ^ 2
                ≤ ∑ l : Fin (2 ^ h₀), ((min_scaled_offset_function h₀ P (α, l) j log_ratio_bound_3 : ℝ) - binary_threshold_indicator h₀ P (α, l) j log_ratio_bound_3) := by
                  refine Finset.sum_le_sum fun l _ => ?_
                  have e1 : approx_bound_fn h η (min_scaled_offset_function h₀ P) (α, l) j μ = min_scaled_offset_function h₀ P (α, l) j log_ratio_bound_3 := ev _
                  have e2 : approx_bound_fn h η (binary_threshold_indicator h₀ P) (α, l) j μ = binary_threshold_indicator h₀ P (α, l) j log_ratio_bound_3 := ev _
                  rw [e1, e2]
                  have h0 : (binary_threshold_indicator h₀ P (α, l) j log_ratio_bound_3 : ℝ) ≤ min_scaled_offset_function h₀ P (α, l) j log_ratio_bound_3 := by
                    exact_mod_cast lower_bound_le_upper_bound_sieve_parity_and_spectral_tools h₀ P (α, l) j log_ratio_bound_3
                  have h1 : (min_scaled_offset_function h₀ P (α, l) j log_ratio_bound_3 : ℝ) ≤ 1 := by exact_mod_cast (hS l).2.1 j log_ratio_bound_3
                  nlinarith [NNReal.coe_nonneg (binary_threshold_indicator h₀ P (α, l) j log_ratio_bound_3)]
              _ ≤ 1 := difference_sum_bounded_by_one h₀ P α j _
          · rw [Set.indicator_of_notMem hm]
            refine le_of_eq (Finset.sum_eq_zero fun l _ => ?_)
            have e1 : approx_bound_fn h η (min_scaled_offset_function h₀ P) (α, l) j μ = 0 :=
              by_contra fun kernel_nonzero_2 => hm (support_in_Ioc (hS l).2.2.2 hh hη kernel_nonzero_2)
            have e2 : approx_bound_fn h η (binary_threshold_indicator h₀ P) (α, l) j μ = 0 :=
              by_contra fun kernel_nonzero_2 => hm (support_in_Ioc (hR l).2.2.2 hh hη kernel_nonzero_2)
            rw [e1, e2]
            simp
        · have hz : ∀ μ : ℝ, (∑ l : Fin (2 ^ h₀),
              ((approx_bound_fn h η (min_scaled_offset_function h₀ P) (α, l) j μ : ℝ) - approx_bound_fn h η (binary_threshold_indicator h₀ P) (α, l) j μ) ^ 2 / μ) = 0 :=
            fun μ => Finset.sum_eq_zero fun l _ => by
              have e1 : approx_bound_fn h η (min_scaled_offset_function h₀ P) (α, l) j μ = 0 :=
                zero_if_all_zero (fun k => (hS l).2.2.1 j k (not_lt.1 hj)) h η μ
              have e2 : approx_bound_fn h η (binary_threshold_indicator h₀ P) (α, l) j μ = 0 :=
                zero_if_all_zero (fun k => (hR l).2.2.1 j k (not_lt.1 hj)) h η μ
              rw [e1, e2]
              simp
          simp only [hz, integral_zero, le_refl]
    _ ≤ m * (((k₁ - k₀ : ℤ) : ℝ) * η) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by exact_mod_cast sub_nonneg.2 hk) hη.le)
        exact_mod_cast (Finset.card_le_card fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          exact hj.2).trans (Finset.card_range m).le

end spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools
