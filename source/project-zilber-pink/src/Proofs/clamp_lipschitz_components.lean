module
public import Proofs.ultraproduct_lattice_hom
import Proofs.step_convolution_properties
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

theorem shift_complement_is_id : clamp_below a k + clamp_above a k = id := by
  funext t
  simp only [Pi.add_apply, id, clamp_below, clamp_above, max_def, min_def]
  split_ifs <;> linarith [k.coe_nonneg]

theorem identity_satisfies_ultrafilter_limit_structure_3 : chain_threshold_structure id := ⟨monotone_id, 1, fun t => by simp⟩

theorem is_monotone_step_function_components_2 (a : ℝ) (k : ℝ≥0) : chain_threshold_structure (clamp_above a k) := by
  refine ⟨fun s t h => by unfold clamp_above; gcongr, k, fun t => ?_⟩
  have m := clamp_above_range (a := a) (k := k) t
  rw [abs_of_nonneg m.1]
  nlinarith [mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem is_monotone_step_function_components_3 (a : ℝ) (k : ℝ≥0) : chain_threshold_structure (clamp_below a k) := by
  refine ⟨fun s t h => by unfold clamp_below; gcongr, 1 + k, fun t => ?_⟩
  have e := congrFun (shift_complement_is_id (a := a) (k := k)) t
  have m := clamp_above_range (a := a) (k := k) t
  simp only [Pi.add_apply, id] at e
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t, mul_nonneg k.coe_nonneg (abs_nonneg t)]

theorem lipschitz_step_function_components (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (clamp_below a k) := by
  rw [show clamp_below a k = fun t => max (min t a) (t + -k) from rfl]
  simpa using (LipschitzWith.id.min_const a).max
    (IsometryEquiv.addRight (-(k : ℝ))).isometry.lipschitzWith

def mid (a : ℝ) (k : ℝ≥0) (y : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L := comp (clamp_above a k) (is_monotone_step_function_components_2 a k) y

def def_complement_element (a : ℝ) (k : ℝ≥0) (y : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L := comp (clamp_below a k) (is_monotone_step_function_components_3 a k) y

theorem sup_mid_eq_self (a : ℝ) (k : ℝ≥0) (y : step_function_structure_entropy_decomposition_determinant L) : def_complement_element a k y ⊞₂ mid a k y = y := by
  rw [sup_convolution_step_formula_orthogonal_pair_lattice_steps_3, def_complement_element, mid,
    inner_product_integral_identities.comp_sum_eq_comp_sum _ _ _ _ (shift_complement_is_id ▸ identity_satisfies_ultrafilter_limit_structure_3)]
  simp only [shift_complement_is_id, step_function_structure_entropy_decomposition_determinant.comp_identity]

theorem mid_step_formula (c : ℝ) :
    (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  unfold mid
  split_ifs with h₀ h₁
  · exact inner_product_integral_identities.comp_step_top_when_unbounded _ _ fun b => h₀.trans (clamp_above_range b).1
  · refine inner_product_integral_identities.comp_step_eq_when_galois _ _ fun b => ?_
    simp only [clamp_above, max_def, min_def]
    split_ifs <;> constructor <;> intro <;> linarith
  · exact inner_product_integral_identities.comp_step_bot_when_bounded _ _ fun b => (clamp_above_range b).2.trans_lt (not_le.1 h₁)

theorem step_formula (c : ℝ) : (def_complement_element a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  unfold def_complement_element
  have := k.coe_nonneg
  split_ifs <;> refine inner_product_integral_identities.comp_step_eq_when_galois _ _ fun b => ?_ <;>
    simp only [clamp_below, max_def, min_def] <;> split_ifs <;> constructor <;> intro <;> linarith

theorem step_smul_step_function (T : L) (c : ℝ) :
    (k • lift_equiv T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [smul_eq_smul_def, scale_step_eq_div, ite_eq_left rfl, const_step_eq_ite, NNReal.coe_zero]
    split_ifs <;> rfl
  · have hk' : (0 : ℝ) < k := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hk)
    rw [smul_step_eq_apply hk, indicator_step_value]
    simp only [div_le_iff₀ hk', zero_mul, one_mul]

theorem mid_is_bounded : (mid a k y).bounded_support_step k where
  low c hc := by rw [mid_step_formula, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by
    rw [mid_step_formula, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right (not_le.2 hc)]

theorem shift_preserves_boundedness_step_function_components {r : ℝ} (h : y.bounded_support_step r) : (def_complement_element a k y).bounded_support_step (r + k) where
  low c hc := by rw [step_formula]; split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by rw [step_formula]; split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem perturbation_boundedness {r c s : ℝ} (h : y.bounded_support_step r) (hc : |c| ≤ s) :
    (y.translate_step c).bounded_support_step (r + s) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  exact ⟨fun b hb => by rw [shift_step_eq_translate]; exact h.low _ (by linarith),
    fun b hb => by rw [shift_step_eq_translate]; exact h.high _ (by linarith)⟩

theorem shift_is_lipschitz (u v : step_function_structure_entropy_decomposition_determinant L) : dist (def_complement_element a k u) (def_complement_element a k v) ≤ dist u v := by
  simpa [def_complement_element] using (step_function_structure_entropy_decomposition_determinant.lipschitz_composition_preserves_lipschitz (is_monotone_step_function_components_3 a k) (lipschitz_step_function_components a k)).dist_le_mul u v

theorem midpoint_distance_bound_step_function_components_3 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • lift_equiv (y.step j)) ^ 2 ≤
      k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  let ψ : ℝ → ℝ := fun t => if j ≤ t then k else 0
  have hψ : ∀ t, 0 ≤ ψ t ∧ ψ t ≤ k := fun t => by simp only [ψ]; split_ifs <;> simp [hk]
  have tag_of : chain_threshold_structure ψ := by
    refine ⟨fun s t h => by simp only [ψ]; split_ifs <;> linarith, k, fun t => ?_⟩
    rw [abs_of_nonneg (hψ t).1]
    nlinarith [hψ t, mul_nonneg hk (abs_nonneg t)]
  have e : k • lift_equiv (y.step j) = comp ψ tag_of y := by
    ext c
    rw [step_smul_step_function]
    split_ifs with hc hc'
    · exact (inner_product_integral_identities.comp_step_top_when_unbounded _ _ fun b => hc.trans (hψ b).1).symm
    · refine (inner_product_integral_identities.comp_step_eq_when_galois _ _ fun b => ?_).symm
      simp only [ψ]
      split_ifs <;> constructor <;> intro <;> linarith
    · exact (inner_product_integral_identities.comp_step_bot_when_bounded _ _ fun b => (hψ b).2.trans_lt (not_le.1 hc')).symm
  rw [e, mid, step_function_structure_entropy_decomposition_determinant.dist_squared_as_integral_inner_product_integral_identities, ← probabilistic_independence_bounds.one_point_lattice_measure_convolution.step_real_interval_eq y (by linarith)]
  calc ∫ t, (clamp_above a k t - ψ t) ^ 2 ∂y.measure_m_equals_opaque_constant
      ≤ ∫ t, (Set.Ico a (a + k)).indicator (fun _ => (k : ℝ) ^ 2) t ∂y.measure_m_equals_opaque_constant := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
          ((integrable_const _).indicator measurableSet_Ico) (ae_of_all _ fun t => ?_)
        simp only [clamp_above, ψ, Set.indicator_apply, Set.mem_Ico, max_def, min_def]
        by_cases hI : a ≤ t ∧ t < a + k
        · rw [ite_eq_left hI]; split_ifs <;> nlinarith
        · rw [ite_eq_right hI]; rcases not_and_or.1 hI with hI | hI <;> split_ifs <;> nlinarith
    _ = _ := by rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_comm]

def refines_steps (y u : step_function_structure_entropy_decomposition_determinant L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem mid_refines_y : refines_steps y (mid a k y) := fun c => by
  rw [mid_step_formula]
  split_ifs <;> simp

theorem mid_satisfies_relation : refines_steps y (def_complement_element a k y) := fun c => by
  rw [step_formula]
  split_ifs <;> exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem refines_steps.translate_step (h : refines_steps y u) (c : ℝ) : refines_steps y (u.translate_step c) := fun d => by
  rw [shift_step_eq_translate]
  exact h _

theorem refines_steps.equivalence_respects_relation (h : refines_steps y u) (h' : refines_steps y v) : step_comparability u v := fun s t => by
  rcases h s with hs | hs | ⟨b, hb⟩
  · exact Or.inr (hs ▸ le_top)
  · exact Or.inl (hs ▸ bot_le)
  rcases h' t with ht | ht | ⟨b', hb'⟩
  · exact Or.inl (ht ▸ le_top)
  · exact Or.inr (ht ▸ bot_le)
  rw [← hb, ← hb']
  exact (le_total b' b).imp (fun hh => y.anti hh) (fun hh => y.anti hh)

theorem gaussian_quantile_distance_bound {r : ℝ≥0} (h : v.bounded_support_step r) (u : step_function_structure_entropy_decomposition_determinant L) : dist u (u.is_rat_trunc r) ≤ 2 * dist u v :=
  dist_to_truncation_bound_orthogonal_pair_lattice_steps_3 h

end entropy_decomposition_determinant.measure_minkowski_constructions.parameter_conditions
