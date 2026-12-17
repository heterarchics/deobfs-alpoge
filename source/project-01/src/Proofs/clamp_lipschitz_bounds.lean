module

public import Proofs.lattice_hom_ultraproduct
import Proofs.convolution_step_bounds
import Proofs.symmetric_two_point_measure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L] {a : ℝ} {k : ℝ≥0} {y u v : step_function_structure_entropy_decomposition_determinant L}

def clamp_above (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def clamp_below (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem clamp_above_range (t : ℝ) : 0 ≤ clamp_above a k t ∧ clamp_above a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem clamp_partition_of_unity : clamp_below a k + clamp_above a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, clamp_below, clamp_above, id, min_def, max_def]
  split_ifs <;> linarith

theorem identity_satisfies_property_ultrafilter_limit_structure_3 : chain_threshold_structure id := ⟨monotone_id, 1, fun t => by simp⟩

theorem clamp_above_monotone (a : ℝ) (k : ℝ≥0) : chain_threshold_structure (clamp_above a k) := by
  refine ⟨fun s t h => by unfold clamp_above; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (clamp_above_range t).1]
  exact (clamp_above_range t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))

theorem clamp_below_monotone (a : ℝ) (k : ℝ≥0) : chain_threshold_structure (clamp_below a k) := by
  refine ⟨fun s t h => by unfold clamp_below; gcongr, 1 + k, fun t => ?_⟩
  have sum : clamp_below a k t + clamp_above a k t = t := congrFun clamp_partition_of_unity t
  obtain ⟨h₀, h₁⟩ := clamp_above_range (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]

theorem clamp_below_is_lipschitz (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (clamp_below a k) := by
  have realized_L_lipschitz := (LipschitzWith.id.min_const a).max (isometry_add_right (-(k : ℝ))).lipschitzWith
  rwa [max_self] at realized_L_lipschitz

def mid (a : ℝ) (k : ℝ≥0) (y : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L := comp (clamp_above a k) (clamp_above_monotone a k) y

def epsilon_index (a : ℝ) (k : ℝ≥0) (y : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L := comp (clamp_below a k) (clamp_below_monotone a k) y

theorem step_decomposition_step_function_components (a : ℝ) (k : ℝ≥0) (y : step_function_structure_entropy_decomposition_determinant L) : epsilon_index a k y ⊞₂ mid a k y = y := by
  rw [epsilon_index, mid, comp_add_distributive_orthogonal_pair_lattice_steps _ _ _ _ (clamp_partition_of_unity ▸ identity_satisfies_property_ultrafilter_limit_structure_3)]
  simpa only [clamp_partition_of_unity] using comp_id_eq_self_orthogonal_pair_lattice_steps identity_satisfies_property_ultrafilter_limit_structure_3 y

theorem mid_step_evaluation (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact inner_product_integral_identities.comp_step_top _ _ fun b => h₀.trans (clamp_above_range b).1
  · refine inner_product_integral_identities.comp_step_iff_eq _ _ fun b => ?_
    simp only [clamp_above, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact inner_product_integral_identities.comp_step_bot _ _ fun b => (clamp_above_range b).2.trans_lt (not_le.1 h₁)

theorem lower_step_evaluation (c : ℝ) : (epsilon_index a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine inner_product_integral_identities.comp_step_iff_eq _ _ fun b => ?_
    simp only [clamp_below, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine inner_product_integral_identities.comp_step_iff_eq _ _ fun b => ?_
    simp only [clamp_below, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]

theorem step_of_scaled_chain (T : L) (c : ℝ) : (k • is_unit_of_is_unit_submodule T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, zero_step_eq_ite]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [smul_step_eq_step_div hk, indicator_step_eq_ite, div_le_iff₀ pos, zero_mul, one_mul]

theorem mid_has : (mid a k y).bounded_support_step k where
  low c hc := by rw [mid_step_evaluation, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [mid_step_evaluation, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]

theorem shift_preserves_step_function_components {r : ℝ} (h : y.bounded_support_step r) : (epsilon_index a k y).bounded_support_step (r + k) where
  low c hc := by
    rw [lower_step_evaluation]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [lower_step_evaluation]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem perturbation_preserves {r c s : ℝ} (h : y.bounded_support_step r) (hc : |c| ≤ s) : (y.is_unit_translation c).bounded_support_step (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩

theorem shift_is_nonexpansive_step_function_components (u v : step_function_structure_entropy_decomposition_determinant L) : dist (epsilon_index a k u) (epsilon_index a k v) ≤ dist u v := by
  simpa only [epsilon_index, NNReal.coe_one, one_mul] using
    (comp_lipschitz (clamp_below_monotone a k) (clamp_below_is_lipschitz a k)).dist_le_mul u v

theorem midpoint_distance_bound_step_function_components_2 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • is_unit_of_is_unit_submodule (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have tag_of : chain_threshold_structure fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have iterated_99_composition : k • is_unit_of_is_unit_submodule (y.step j) = comp _ tag_of y := by
    ext c
    rw [step_of_scaled_chain]
    split_ifs with c₀ c₁
    · exact (inner_product_integral_identities.comp_step_top _ _ fun b => by split_ifs <;> linarith).symm
    · exact (inner_product_integral_identities.comp_step_iff_eq _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (inner_product_integral_identities.comp_step_bot _ _ fun b => by split_ifs <;> linarith).symm
  rw [iterated_99_composition, mid, dist_comp_sq_integral, ← probabilistic_independence_bounds.one_point_lattice_measure_convolution.step_real_interval_eq y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := clamp_above_range (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [clamp_above, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [clamp_above, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]

def refines_steps (y u : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem mid_refines_y : refines_steps y (mid a k y) := fun c => by
  rw [mid_step_evaluation]
  split_ifs <;> simp

theorem shift_refines_y : refines_steps y (epsilon_index a k y) := fun c => by
  rw [lower_step_evaluation]
  split_ifs <;> simp

theorem refines_steps.is_unit_translation (h : refines_steps y u) (c : ℝ) : refines_steps y (u.is_unit_translation c) := fun _ => h _

theorem refines_steps.step_refines_respects_equiv (h : refines_steps y u) (h' : refines_steps y v) : def_step_comparable u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l

theorem gaussian_approximation_error {r : ℝ≥0} (h : v.bounded_support_step r) (u : step_function_structure_entropy_decomposition_determinant L) : dist u (u.is_unit_dilation r) ≤ 2 * dist u v := by
  have short := (clamp_operator_lipschitz r).dist_le_mul u v
  rw [h.scale_by_idempotent, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.is_unit_dilation r) v]

end entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
