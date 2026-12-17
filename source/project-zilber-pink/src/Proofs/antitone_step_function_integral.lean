module
public import Proofs.shifted_step_subobject

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.matrix_rank_step_function
universe u

theorem antitone_integral_limit_at_zero_matrix_rank_step_function_3 {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  refine tendsto_order.2 ⟨fun w hw => ?_, fun u hu => ?_⟩
  ·
    obtain ⟨δ, hGδ, hδ : 0 < δ⟩ := ((cont.eventually (lt_mem_nhds hw)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
    have lo := intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const hG.intervalIntegrable
      fun t ht => hG ht.2
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hGδ hδ).trans_le (by simpa using lo)))]
      with i hi
    have := intervalIntegral.integral_mono_on (μ := volume) hδ.le (hg i).intervalIntegrable intervalIntegrable_const
      fun t ht => hg i ht.1
    exact lt_of_mul_lt_mul_left (hi.trans_le (by simpa using this)) hδ.le
  ·
    obtain ⟨δ, hGδ, hδ : δ < 0⟩ := ((cont.eventually (gt_mem_nhds hu)).filter_mono
      (nhdsWithin_le_nhds (s := Iio 0))).and self_mem_nhdsWithin |>.exists
    have up := intervalIntegral.integral_mono_on (μ := volume) hδ.le hG.intervalIntegrable intervalIntegrable_const
      fun t ht => hG ht.1
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((by simpa using up : _ ≤ -δ * G δ).trans_lt
      (mul_lt_mul_of_pos_left hGδ (neg_pos.2 hδ))))] with i hi
    have := intervalIntegral.integral_mono_on (μ := volume) hδ.le intervalIntegrable_const (hg i).intervalIntegrable
      fun t ht => hg i ht.2
    exact lt_of_mul_lt_mul_left ((by simpa using this : -δ * g i 0 ≤ _).trans_lt hi) (neg_pos.2 hδ).le

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def discrete_step_function (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules v fun i => (y i).step (b - β i))

omit [Fintype κ] in
theorem antitone_matrix_rank_step_function (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (discrete_step_function v y β) := fun _ _ h =>
  rank_monotone_in_naturals (rank_monotone_in_submodules v fun i => (y i).anti (sub_le_sub_right h _))

theorem continuous_at_matrix_rank_step_function (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b - β i)) : ContinuousAt (discrete_step_function v y β) b := by
  have key : ∀ c, |discrete_step_function v y β c - discrete_step_function v y β b| ≤ ∑ i, |val ((y i).step (c - β i)) - val ((y i).step (b - β i))| := by
    intro c
    rcases le_total c b with hc | hc
    · rw [abs_of_nonneg (sub_nonneg.2 (antitone_matrix_rank_step_function v y β hc))]
      exact (norm_diff_bound_by_size_diff v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
        (Finset.sum_le_sum fun i _ => le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.2 (antitone_matrix_rank_step_function v y β hc)), neg_sub]
      exact (norm_diff_bound_by_size_diff v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
        (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (abs_sub_comm _ _).le)
  have lim := tendsto_finsetSum Finset.univ fun i _ =>
    (((h i).tendsto.comp ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b - β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun c => (Real.norm_eq_abs _).trans_le (key c)) lim

variable [DecidableEq ρ]

omit [Fintype ρ] [Fintype κ] in
theorem from_cols_preserves_condition (v : Matrix ρ κ ℤ) : has_standard_column_property (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j =>
  ⟨.inr j, fun j' => by rw [Matrix.fromCols_apply_inr, Matrix.one_apply]⟩

omit [Fintype κ] in
theorem step_function_integral_shift (hm : M.lift_sum_formula = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (φ b : ℝ) : discrete_step_function (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ : ℝ) else discrete_step_function v (fun i => y (.inl i)) β b := by
  simp only [discrete_step_function, rank_from_cols_decompose, Sum.elim_inl, Sum.elim_inr, hy, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, sub_nonpos]
  split_ifs with h
  · rw [rank_eq_top_of_unit_columns (U := fun _ => ⊤) fun j => ⟨j, rfl, fun j' => Matrix.one_apply⟩, sup_top_eq,
      finite_strict_complete_distance.rank_top_formula, hm, mul_one]
  · rw [show weighted_sup_of_submodules (M := M) (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from total_rank_bot _, sup_bot_eq]

theorem integral_step_function_formula_matrix_rank_step_function_3 (hm : M.lift_sum_formula = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (a b : ℝ) : ∫ t in a..b, discrete_step_function v (fun i => y (.inl i)) β t = (b - a) * Fintype.card ρ -
      (integrated_counting_function (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        integrated_counting_function (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (le_of_not_ge hab)]; ring
  have int : ∀ φ, Integrable (counting_function_with_offset (Matrix.fromCols v 1) y (Sum.elim β fun _ => φ)) := fun φ => by
    rw [volume_function_step_formula hm (from_cols_preserves_condition v)]; exact step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_3 _
  have e : ∀ t, counting_function_with_offset (Matrix.fromCols v 1) y (Sum.elim β fun _ => b) t - counting_function_with_offset (Matrix.fromCols v 1) y
      (Sum.elim β fun _ => a) t = (Ioc a b).indicator (fun t => Fintype.card ρ - discrete_step_function v (fun i => y (.inl i)) β t) t := by
    intro t
    show discrete_step_function _ y _ t - _ - (discrete_step_function _ y _ t - _) = _
    rw [step_function_integral_shift hm v hy, step_function_integral_shift hm v hy]
    rcases le_or_gt t a with hypotheses_imply_all_satisfying | hypotheses_imply_all_satisfying
    · rw [ite_eq_left hypotheses_imply_all_satisfying, ite_eq_left (hypotheses_imply_all_satisfying.trans hab), indicator_of_notMem fun h => h.1.not_ge hypotheses_imply_all_satisfying]; ring
    rcases le_or_gt t b with product_valuation_bound_relation_valuation_construction | product_valuation_bound_relation_valuation_construction
    · rw [ite_eq_right hypotheses_imply_all_satisfying.not_ge, ite_eq_left product_valuation_bound_relation_valuation_construction, indicator_of_mem (show t ∈ Ioc a b from ⟨hypotheses_imply_all_satisfying, product_valuation_bound_relation_valuation_construction⟩)]; ring
    · rw [ite_eq_right hypotheses_imply_all_satisfying.not_ge, ite_eq_right product_valuation_bound_relation_valuation_construction.not_ge, indicator_of_notMem fun h => h.2.not_gt product_valuation_bound_relation_valuation_construction]; ring
  rw [integrated_counting_function, integrated_counting_function, ← integral_sub (int b) (int a), integral_congr_ae (.of_forall e), integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_sub intervalIntegrable_const
    (antitone_matrix_rank_step_function _ _ _).intervalIntegrable, intervalIntegral.integral_const, smul_eq_mul]
  ring

end entropy_decomposition_determinant.matrix_rank_step_function
