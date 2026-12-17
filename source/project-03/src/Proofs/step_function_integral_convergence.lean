module

public import Proofs.step_subobject_valuation

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_rank_step_function
universe u

theorem antitone_integral_limit_at_zero_matrix_rank_step_function_2 {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  have low : ∀ {f : ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → (b - a) * f b ≤ ∫ t in a..b, f t := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const hf.intervalIntegrable
      fun t ht => hf ht.2
  have high : ∀ {f : ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → ∫ t in a..b, f t ≤ (b - a) * f a := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab hf.intervalIntegrable intervalIntegrable_const
      fun t ht => hf ht.1
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h_delta_prime_bound : 0 < δ - 0 := sub_pos.2 hδ
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hc' h_delta_prime_bound).trans_le (low hG hδ.le)))]
      with i hi using lt_of_mul_lt_mul_left (hi.trans_le (high (hg i) hδ.le)) h_delta_prime_bound.le
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have h_delta_prime_bound : 0 < 0 - δ := sub_pos.2 hδ
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((high hG hδ.le).trans_lt (mul_lt_mul_of_pos_left hc' h_delta_prime_bound)))]
      with i hi using lt_of_mul_lt_mul_left ((low (hg i) hδ.le).trans_lt hi) h_delta_prime_bound.le

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def discrete_step_function (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun i => (y i).step (b - β i))

omit [Fintype κ] in
theorem discrete_function_is_antitone (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (discrete_step_function v y β) :=
  fun _ _ h => rank_mono_2 (total_rank_monotone v fun i => (y i).anti (sub_le_sub_right h _))

theorem step_function_composite_continuous_at (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b - β i)) : ContinuousAt (discrete_step_function v y β) b := by
  have bound : ∀ c c', c ≤ c' → discrete_step_function v y β c - discrete_step_function v y β c' ≤
      ∑ i, |val ((y i).step (c - β i)) - val ((y i).step (c' - β i))| := fun c c' hc =>
    (matrix_weight_monotone_subtraction v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
      (Finset.sum_le_sum fun i _ => le_abs_self _)
  have lim := tendsto_finsetSum Finset.univ fun i _ => (((h i).tendsto.comp
    ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b - β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun c => ?_) lim)
  rw [Real.dist_eq]
  rcases le_total c b with hc | hc
  · rw [abs_of_nonneg (sub_nonneg.2 (discrete_function_is_antitone v y β hc))]
    exact bound c b hc
  · rw [abs_of_nonpos (sub_nonpos.2 (discrete_function_is_antitone v y β hc)), neg_sub]
    exact (bound b c hc).trans_eq (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _)

variable [DecidableEq ρ]

omit [Fintype ρ] [Fintype κ] in
theorem from_cols_identity_property (v : Matrix ρ κ ℤ) : has_standard_column_property (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) :=
  fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩

omit [Fintype κ] in
theorem step_function_from_cols_expansion (hm : M.top_val = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (φ b : ℝ) : discrete_step_function (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ : ℝ) else discrete_step_function v (fun i => y (.inl i)) β b := by
  simp only [discrete_step_function, total_rank_fromCols, hy, Sum.elim_inl, Sum.elim_inr, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, sub_nonpos]
  split_ifs
  · rw [show weighted_sup_of_submodules (1 : Matrix ρ ρ ℤ) (fun _ => ⊤) = ⊤ from total_rank_top_of_full_rank fun j => ⟨j, fun _ => Matrix.one_apply⟩,
      sup_top_eq, finite_strict_complete_distance.val_top_formula, hm, mul_one]
  · rw [show weighted_sup_of_submodules (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from total_rank_bot _, sup_bot_eq]

theorem integral_step_function_formula_matrix_rank_step_function_2 (hm : M.top_val = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (a b : ℝ) : ∫ t in a..b, discrete_step_function v (fun i => y (.inl i)) β t = (b - a) * Fintype.card ρ -
      (integrated_counting_function (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        integrated_counting_function (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (not_le.1 hab).le]
    ring
  have int : ∀ φ : ℝ, Integrable (counting_function_with_offset (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ)) := fun φ =>
    step_count_formula hm (from_cols_identity_property v) y _ ▸ step_function_structure_entropy_decomposition_determinant.integrable_step_minus_threshold _
  have diff : ∀ t, counting_function_with_offset (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) t -
      counting_function_with_offset (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a) t =
      (Ioc a b).indicator (fun t => Fintype.card ρ - discrete_step_function v (fun i => y (.inl i)) β t) t := fun t => by
    refine (sub_sub_sub_cancel_right _ _ _).trans ?_
    change discrete_step_function _ _ _ t - discrete_step_function _ _ _ t = _
    rw [step_function_from_cols_expansion hm v hy, step_function_from_cols_expansion hm v hy]
    rcases le_or_gt t a with h₁ | h₁
    · simp [h₁, h₁.trans hab, h₁.not_gt]
    · by_cases h₂ : t ≤ b <;> simp [h₁, h₁.not_ge, h₂]
  rw [integrated_counting_function, integrated_counting_function, ← integral_sub (int b) (int a)]
  simp only [diff]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub intervalIntegrable_const (discrete_function_is_antitone _ _ _).intervalIntegrable]
  simp

end entropy_decomposition_determinant.matrix_rank_step_function
