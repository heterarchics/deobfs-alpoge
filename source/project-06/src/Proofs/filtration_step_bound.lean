module

public import Proofs.column_span_supremum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_discrepancy_bounds
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

theorem integral_bound_by_shift {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g) (g_at_base : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hi' : ∀ a b, IntervalIntegrable (fun t => g (t - δ)) volume a b := fun a b =>
    Antitone.intervalIntegrable fun s t hst => hg (sub_le_sub_right hst δ)
  have left : ∫ a in Set.Iic c, h a ≤ 0 := setIntegral_nonpos measurableSet_Iic h₁
  have right : ∫ a in Set.Ioi c, h a ≤ δ * g (c - δ) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id) ?_
    filter_upwards [eventually_ge_atTop c] with r hr
    have e₁ : ∫ a in c..r, h a ≤ ∫ a in c..r, (g (a - δ) - g a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hh.intervalIntegrable ((hi' c r).sub (hi c r))
        fun a ha => h₂ a ha.1
    rw [intervalIntegral.integral_sub (hi' c r) (hi c r), intervalIntegral.integral_comp_sub_right] at e₁
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) c) (hi c r)
    have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) (r - δ)) (hi (r - δ) r)
    have e₄ : 0 ≤ ∫ a in (r - δ)..r, g a := intervalIntegral.integral_nonneg (by linarith) fun a _ => g_at_base a
    have e₅ : ∫ a in (c - δ)..c, g a ≤ ∫ _ in (c - δ)..c, g (c - δ) :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const fun a ha => hg ha.1
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e₅
    change ∫ a in c..r, h a ≤ _
    linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hh.integrableOn hh.integrableOn]
  linarith

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def scaled_y0_plus_theta (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  matrix_image (matrix_map_int_to_ring K v) fun i => (y i).step (a - β i)

theorem step_count_formula (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    counting_function_with_offset v y β a = finite_strict_complete_distance.log_cubed_bound (scaled_y0_plus_theta v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  rw [counting_function_with_offset, matrix_sub_unit_commutes, scaled_y0_plus_theta]

theorem antitone_of_weighted_step_bound (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (scaled_y0_plus_theta v y β) :=
  fun _ _ h => matrix_span_monotone _ fun i => (y i).anti (sub_le_sub_right h _)

theorem step_bound_le_weighted_sum (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).mod_index (fun j => (v j i : K)) ≤ scaled_y0_plus_theta v y β a :=
  column_span_le_sup (matrix_map_int_to_ring K v) (fun i => (y i).step (a - β i)) i

theorem dual_bound_via_antitone_test [DecidableEq ρ] (hm : M.top_val = 1) {v : Matrix ρ κ ℤ} (boolean_component_weight : has_standard_column_property v) {y : κ → M.F}
    {β sh : κ → ℝ} (h_approx_cond_2 : ∀ β', integrated_counting_function v y β + ∑ i, sh i * (β' i - β i) ≤ integrated_counting_function v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (g_at_base : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).mod_index (fun j => (v j k : K)) ≤ scaled_y0_plus_theta v y β a)
    (h₂ : ∀ a, c < a → finite_strict_complete_distance.log_cubed_bound (M := M) (scaled_y0_plus_theta v y β a ⊔ ((y k).step (a - δ - β k)).mod_index fun j => (v j k : K)) -
      finite_strict_complete_distance.log_cubed_bound (scaled_y0_plus_theta v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := Function.update β k (β k + δ) with hβ'
  have hsum : ∑ i, sh i * (β' i - β i) = sh k * δ := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hβ', hi]) (by simp)]
    simp [hβ']
  have hle : ∀ a, scaled_y0_plus_theta v y β' a ≤ scaled_y0_plus_theta v y β a ⊔ ((y k).step (a - δ - β k)).mod_index fun j => (v j k : K) :=
    fun a => sup_column_spans_le fun i => by
      by_cases hi : i = k
      · subst hi
        rw [show a - β' i = a - δ - β i by simp [hβ']; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (step_bound_le_weighted_sum v y β a i).trans le_sup_left
  have hint := integrable_weighted_sum hm boolean_component_weight y
  have key := integral_bound_by_shift ((hint β').sub (hint β)) hg g_at_base hδ.le (c := c) (fun a ha => ?_) fun a ha => ?_
  · have h := h_approx_cond_2 β'
    simp only [Pi.sub_apply] at key
    rw [integral_sub (hint β') (hint β)] at key
    rw [hsum, integrated_counting_function, integrated_counting_function] at h
    exact le_of_mul_le_mul_right (by linarith) hδ
  · have := finite_strict_complete_distance.rank_mono_x ((hle a).trans (sup_le le_rfl (h₁ a ha)))
    simp only [Pi.sub_apply, step_count_formula]
    linarith
  · have := finite_strict_complete_distance.rank_mono_x (hle a)
    have := h₂ a ha
    simp only [Pi.sub_apply, step_count_formula]
    linarith

structure filtration_structure_filtration_discrepancy_bounds [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = matrix_image 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ mod_index (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def scaled_filtration_vectors (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def filtration_shift_parameters (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem from_cols_identity_property [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    has_standard_column_property (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩

omit [Fintype ρ] [Fintype κ] in
theorem from_cols_identity_coeq [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]

namespace filtration_structure_filtration_discrepancy_bounds
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ} {S : ℕ → M.Sub ρ}
  (h : filtration_structure_filtration_discrepancy_bounds y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (h_threshold_pos : 0 < ϑ)
include h

theorem succ_le_pow_two_succ_power_of_two_bounds (i : Fin n) : S i ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_left

theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.succ_le_pow_two_succ_power_of_two_bounds ⟨k, hk⟩)

theorem filtration_contains_column (i : Fin n) : mod_index (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_right

theorem sum_decomposition_by_index (hm : M.top_val = 1) :
    ∑ k, Sum.elim (fun j => finite_strict_complete_distance.log_cubed_bound ((y j).step (b j)))
      (fun i : Fin n => finite_strict_complete_distance.log_cubed_bound (S (i + 1)) - finite_strict_complete_distance.log_cubed_bound (S i)) k = Fintype.card ρ := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun i => finite_strict_complete_distance.log_cubed_bound (S (i + 1)) - finite_strict_complete_distance.log_cubed_bound (S i)),
    Finset.sum_range_sub (fun i => finite_strict_complete_distance.log_cubed_bound (S i)), h.zero, h.last, identity_column_span_length_sum, finite_strict_complete_distance.val_top_formula, hm]
  ring

include hξ h_threshold_pos

theorem filtration_step_bound_filtration_rank_increments {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ scaled_y0_plus_theta (Matrix.fromCols 1 v) (scaled_filtration_vectors n y ξ) (filtration_shift_parameters n b ξ ϑ) a := by
  have neg_varpi_le_xi : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  induction k with
  | zero =>
    rw [h.zero]
    refine sup_column_spans_le fun j => le_trans ?_ (step_bound_le_weighted_sum _ _ _ a (.inl j))
    rw [from_cols_identity_coeq]
    refine valuation_mono_sub _ ?_
    simp only [scaled_filtration_vectors, filtration_shift_parameters, Sum.elim_inl, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hξ]
    refine (y j).anti ?_
    rw [div_le_iff₀ neg_varpi_le_xi]
    simp only [Nat.cast_zero, mul_zero, neg_zero] at ha
    linarith
  | succ k ih =>
    push_cast at ha
    rw [h.succ ⟨k, hk⟩]
    refine sup_le (ih (by omega) (by linarith)) (le_trans ?_ (step_bound_le_weighted_sum _ _ _ a (.inr ⟨k, hk⟩)))
    refine valuation_mono_sub _ ?_
    simp only [scaled_filtration_vectors, filtration_shift_parameters, Sum.elim_inr, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    rw [ite_eq_left (by linarith)]

variable (hm : M.top_val = 1) {sh : ρ ⊕ Fin n → ℝ}
  (h_approx_cond_2 : ∀ β', integrated_counting_function (Matrix.fromCols 1 v) (scaled_filtration_vectors n y ξ) (filtration_shift_parameters n b ξ ϑ) + ∑ i, sh i * (β' i - filtration_shift_parameters n b ξ ϑ i) ≤
    integrated_counting_function (Matrix.fromCols 1 v) (scaled_filtration_vectors n y ξ) β')
include hm h_approx_cond_2

theorem dual_bound_filtration_increment (i : Fin n) : sh (.inr i) ≤ finite_strict_complete_distance.log_cubed_bound (S (i + 1)) - finite_strict_complete_distance.log_cubed_bound (S i) := by
  have hC : 0 ≤ finite_strict_complete_distance.log_cubed_bound (S (i + 1)) - finite_strict_complete_distance.log_cubed_bound (S i) := sub_nonneg.2 (finite_strict_complete_distance.rank_mono_x (h.succ_le_pow_two_succ_power_of_two_bounds i))
  set C := finite_strict_complete_distance.log_cubed_bound (S (i + 1)) - finite_strict_complete_distance.log_cubed_bound (S i) with h_c_def_4
  set c : ℝ := -(ϑ * ((i : ℕ) + 1)) with hc
  have hg : Antitone fun a : ℝ => if a ≤ c then C else 0 := fun a a' h_idempotent_6 => by
    by_cases h' : a' ≤ c
    · simp [h', h_idempotent_6.trans h']
    · simp only [h', ite_false]
      split_ifs
      exacts [hC, le_rfl]
  have key := dual_bound_via_antitone_test hm (from_cols_identity_property v) h_approx_cond_2 (.inr i) hg (fun a => by split_ifs; exacts [hC, le_rfl])
    (c := c) h_threshold_pos (fun a ha => ?_) fun a ha => ?_
  · rwa [ite_eq_left (by linarith)] at key
  · exact (valuation_mono_sub _ le_top).trans ((h.filtration_contains_column i).trans (h.filtration_step_bound_filtration_rank_increments hξ h_threshold_pos i.2 (by push_cast; exact ha)))
  · rw [ite_eq_right ha.not_ge, sub_zero]
    simp only [scaled_filtration_vectors, Sum.elim_inr, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, show filtration_shift_parameters n b ξ ϑ (.inr i) = c from rfl, sub_nonpos]
    split_ifs with ha'
    · refine (length_join_antitone (h.filtration_step_bound_filtration_rank_increments hξ h_threshold_pos i.2.le (by linarith)) _).trans ?_
      rw [h_c_def_4, h.succ i]
      exact le_rfl
    · rw [mod_index, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_bot_submodule_lattice_operations_3, sup_bot_eq, sub_self]

theorem dual_bound_initial_step (j : ρ) : sh (.inl j) ≤ finite_strict_complete_distance.log_cubed_bound ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  have neg_varpi_le_xi : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ
  have hanti : Antitone fun a => (scaled_filtration_vectors n y ξ (.inl j)).step (a - filtration_shift_parameters n b ξ ϑ (.inl j)) :=
    fun _ _ h_idempotent_6 => (scaled_filtration_vectors n y ξ (.inl j)).anti (sub_le_sub_right h_idempotent_6 _)
  have key := dual_bound_via_antitone_test hm (from_cols_identity_property v) h_approx_cond_2 (.inl j)
    (g := fun a => finite_strict_complete_distance.log_cubed_bound ((scaled_filtration_vectors n y ξ (.inl j)).step (a - filtration_shift_parameters n b ξ ϑ (.inl j))))
    (fun _ _ h_idempotent_6 => finite_strict_complete_distance.rank_mono_x (hanti h_idempotent_6)) (fun _ => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (c := -(ϑ * n)) one_pos
    (fun a ha => le_top.trans (h.last ▸ h.filtration_step_bound_filtration_rank_increments hξ h_threshold_pos le_rfl ha))
    fun a _ => length_join_vector_bound _ (hanti (sub_le_self a zero_le_one)) (step_bound_le_weighted_sum _ _ _ a _)
  simp only [scaled_filtration_vectors, filtration_shift_parameters, Sum.elim_inl, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hξ] at key
  convert key using 3
  field_simp
  ring
end filtration_structure_filtration_discrepancy_bounds

theorem tendsto_step_rank_at_top (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => finite_strict_complete_distance.log_cubed_bound (y.step (b - c / Real.exp t))) atTop (𝓝 (finite_strict_complete_distance.log_cubed_bound (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (Real.exp_pos s) (Real.exp_le_exp.2 hst)) b)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (sub_le_self b (by positivity)))
    rw [y.left b]
    refine le_iInf₂ fun a ha => iInf_le_of_le (Real.log (c / (b - a))) (le_of_eq ?_)
    have hab : 0 < b - a := sub_pos.2 ha
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  exact e ▸ valued_complete_lattice.val_antitone_tendsto_iInf hanti

end filtration_discrepancy_bounds
end entropy_decomposition_determinant
