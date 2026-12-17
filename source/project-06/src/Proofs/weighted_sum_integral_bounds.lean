module

public import Proofs.counting_function_gaussian
import Proofs.step_function_integral_convergence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matrix_rank_step_function
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

theorem integral_equiv_reindex {N : Type} [class_with_size_at_least_two N] [DecidableEq N] (F : path_x N → M.F) (s : zeta_function_structure N ρ κ) :
    integrated_step_function F s = integrated_counting_function s.v (fun i => F (s.x i)) s.β := by
  rw [integrated_step_function, dite_eq_left (Finite.of_fintype ρ), Subsingleton.elim (Fintype.ofFinite ρ) ‹_›]
  rfl

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.top_val = 1) (boolean_component_weight : has_standard_column_property v)
include hm boolean_component_weight
theorem integrable_weighted_sum (y : κ → M.F) (β : κ → ℝ) : Integrable (counting_function_with_offset v y β) :=
  step_count_formula hm boolean_component_weight y β ▸ step_function_structure_entropy_decomposition_determinant.integrable_step_minus_threshold _
theorem weighted_sum_shift (y : κ → M.F) (β : κ → ℝ) : integrated_counting_function v y β = integrated_counting_function v (fun i => (y i).is_unit_translation (β i)) 0 := by
  rw [support_eq_step_subobject hm boolean_component_weight, support_eq_step_subobject hm boolean_component_weight]
  congr 1
  ext1
  funext b
  simp only [step_subobject_eval, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, Pi.zero_apply, sub_zero]
private theorem weighted_sum_lipschitz_one_sided (y y' : κ → M.F) (β : κ → ℝ) : integrated_counting_function v y β - integrated_counting_function v y' β ≤ ∑ i, dist (y i) (y' i) := by
  have int : ∀ i, Integrable fun b => valued_lattice.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) := fun i =>
    step_function_structure_entropy_decomposition_determinant.integrable_rel_of_steps ((y i).is_unit_translation (β i)) ((y' i).is_unit_translation (β i))
  calc integrated_counting_function v y β - integrated_counting_function v y' β = ∫ b, (counting_function_with_offset v y β b - counting_function_with_offset v y' β b) :=
        (integral_sub (integrable_weighted_sum hm boolean_component_weight y β) (integrable_weighted_sum hm boolean_component_weight y' β)).symm
    _ ≤ ∫ b, ∑ i, valued_lattice.rel ((y i).step (b - β i)) ((y' i).step (b - β i)) :=
        integral_mono ((integrable_weighted_sum hm boolean_component_weight y β).sub (integrable_weighted_sum hm boolean_component_weight y' β))
          (integrable_finsetSum _ fun i _ => int i)
          fun b => (sub_sub_sub_cancel_right _ _ _).trans_le (total_rank_diff_le_sum_rel v _ _)
    _ ≤ ∑ i, dist (y i) (y' i) := by
        rw [integral_finsetSum _ fun i _ => int i]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← step_function_structure_entropy_decomposition_determinant.shift_preserves_distance_orthogonal_pair_lattice_steps (y i) (y' i) (β i)]
        exact step_function_structure_entropy_decomposition_determinant.integral_rel_bounded_by_dist (L := M.Sub Unit) hm ((y i).is_unit_translation (β i)) ((y' i).is_unit_translation (β i))
theorem weighted_sum_lipschitz (y y' : κ → M.F) (β : κ → ℝ) : |integrated_counting_function v y β - integrated_counting_function v y' β| ≤ ∑ i, dist (y i) (y' i) :=
  abs_sub_le_iff.2 ⟨weighted_sum_lipschitz_one_sided hm boolean_component_weight y y' β, by simpa only [dist_comm] using weighted_sum_lipschitz_one_sided hm boolean_component_weight y' y β⟩
theorem weighted_sum_homogeneous (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * integrated_counting_function v y β := by
  rw [support_eq_step_subobject hm boolean_component_weight, support_eq_step_subobject hm boolean_component_weight, step_subobject_smul, step_function_structure_entropy_decomposition_determinant.mass_smul]
theorem weighted_sum_convex (y : κ → M.F) : ConvexOn ℝ Set.univ (integrated_counting_function v y) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have le := step_function_structure_entropy_decomposition_determinant.value_monotone_in_step
    (step_subobject_convex_bound boolean_component_weight y β β' (NNReal.coe_pos.1 hs).ne' (NNReal.coe_pos.1 ht).ne' hst)
  rwa [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.mass_smul, step_function_structure_entropy_decomposition_determinant.mass_smul, ← support_eq_step_subobject hm, ← support_eq_step_subobject hm, ← support_eq_step_subobject hm] at le
end

theorem two_point_integral_formula (hm : M.top_val = 1) (y y' : M.F) (ϑ : ℝ) :
    integrated_counting_function (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure y y' := by
  have boolean_component_weight : has_standard_column_property (fun (_ : Unit) (_ : Bool) => (1 : ℤ)) := fun _ => ⟨true, fun _ => rfl⟩
  have one_is_id : ∀ U : M.Sub Unit, matroid_structure_entropy_decomposition_determinant_2.Sub.mod_index (fun _ : Unit => ((1 : ℤ) : K)) U = U := fun U =>
    (congrArg U.map (by ext; simp)).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one U)
  have lp_element_measurable : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  rw [support_eq_step_subobject hm boolean_component_weight, step_function_structure_entropy_decomposition_determinant.step_mean, step_function_structure_entropy_decomposition_determinant.unique_by_step _ (μ := (step_function_structure_entropy_decomposition_determinant.joint_step_measure y y').map fun p => max p.1 (p.2 + ϑ)) fun b => ?_,
    integral_map lp_element_measurable.aemeasurable (by fun_prop)]
  have step : (step_subobject boolean_component_weight (fun b => if b then y' else y) fun b => if b then ϑ else 0).step b =
      y'.step (b - ϑ) ⊔ y.step b := by
    refine (step_subobject_eval boolean_component_weight _ _ b).trans ?_
    simp only [weighted_sup_of_submodules, one_is_id, iSup_bool_eq, ite_true, Bool.false_eq_true, ite_false, sub_zero]
  have pre : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici b =
      Set.Ici b ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (b - ϑ) := by
    ext p
    simp
  have union := measureReal_union_add_inter (μ := step_function_structure_entropy_decomposition_determinant.joint_step_measure y y') (s := Set.Ici b ×ˢ Set.univ)
    (t := Set.univ ×ˢ Set.Ici (b - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
  rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula, step_function_structure_entropy_decomposition_determinant.pair_measure_half_line,
    step_function_structure_entropy_decomposition_determinant.coupling_real_univ_prod_icI_eq_val_step] at union
  rw [map_measureReal_apply lp_element_measurable measurableSet_Ici, pre, step, sup_comm]
  linarith [valued_lattice.val_add_lattice (y.step b) (y'.step (b - ϑ))]
theorem discrete_weighted_sum_formula [DecidableEq ρ] (hm : M.top_val = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    integrated_counting_function (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).step_mean + β j) := by
  have e : ∀ j, (y j).step_mean + β j = ((y j).is_unit_translation (β j)).step_mean := fun j => by
    rw [step_function_structure_entropy_decomposition_determinant.mass_add_const, show top_val (M.Sub Unit) = 1 from hm, mul_one]
  simp only [e]
  simp only [step_function_structure_entropy_decomposition_determinant.value_equals_integral_of_step]
  rw [← integral_finsetSum _ fun j _ => step_function_structure_entropy_decomposition_determinant.integrable_step_minus_threshold _]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [counting_function_with_offset, identity_matrix_weight_sum, Finset.sum_sub_distrib, show top_val (M.Sub Unit) = 1 from hm]
  congr 1
  split_ifs <;> simp

theorem tendsto_step_function_limit {I : Type*} (l : Filter I) {A : Type} (M : I → finite_strict_complete_distance.{u} K) (hM : ∀ i, (M i).top_val = 1)
    (y : ∀ i, A → (M i).F) (N : finite_strict_complete_distance.{u} K) (hN : N.top_val = 1) (z : A → N.F) (le_add_dup : ∀ a b, (z a).C_measure_equals {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      has_standard_column_property v → Tendsto (fun i => integrated_counting_function v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (integrated_counting_function v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun k => (a k).elim ⊤ (step_sub_unit (y i)))) l
      (𝓝 (finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun k => (a k).elim ⊤ (step_sub_unit z)))) := by
  classical
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  let a' : κ ⊕ ρ → Option A := Sum.elim (fun k => (a k).map Prod.fst) fun _ => none
  have read : ∀ {P : finite_strict_complete_distance.{u} K} (x : A → P.F), finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules v fun k => (a k).elim ⊤ (step_sub_unit x)) =
      discrete_step_function v (fun k => (a' (.inl k)).elim 0 x) β 0 := fun x => by
    rw [discrete_step_function]
    congr 2
    funext k
    rcases hk : a k with _ | p <;> simp [β, a', hk, step_sub_unit, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
  simp only [read]
  refine antitone_integral_limit_at_zero_matrix_rank_step_function_2 (fun i => discrete_function_is_antitone _ _ _) (discrete_function_is_antitone _ _ _)
    (step_function_composite_continuous_at _ _ _ fun k => ?_) fun s t => ?_
  · rcases hk : a k with _ | p
    · refine (continuousAt_const (y := val (⊤ : N.Sub Unit))).congr ?_
      filter_upwards [gt_mem_nhds (show 0 - β k < 0 by simp [β, hk])] with c hc
      simp [a', hk, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite, hc.le]
    · exact step_function_structure_entropy_decomposition_determinant.continuous_at_step_when_no_atom _ (by simpa [a', hk] using le_add_dup _ _)
  · simp only [fun i => integral_step_function_formula_matrix_rank_step_function_2 (hM i) v (y := fun k => (a' k).elim 0 (y i)) (fun _ => rfl),
      integral_step_function_formula_matrix_rank_step_function_2 hN v (y := fun k => (a' k).elim 0 z) fun _ => rfl]
    exact ((h _ a' _ (from_cols_identity_property v)).sub (h _ a' _ (from_cols_identity_property v))).const_sub _

section Laws
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {M : finite_strict_complete_distance.{u} ℚ} (hm : M.top_val = 1) (Q : path_x N → Prop)
  (F : path_x N → M.F)
include hm
omit hm [Fintype κ] [DecidableEq N] in
private theorem step_function_sum_decomposition_entropy_decomposition_determinant {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : zeta_function_structure N ρ κ)
    (s' : zeta_function_structure N ρ' κ') (b : ℝ) : counting_function_with_offset t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      counting_function_with_offset s.v (fun i => F (s.x i)) s.β b + counting_function_with_offset s'.v (fun i => F (s'.x i)) s'.β b +
        (finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules s.v fun i => (F (s.x i)).step (b - s.β i)) +
            finite_strict_complete_distance.log_cubed_bound (weighted_sup_of_submodules s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [counting_function_with_offset, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring
theorem step_function_additivity {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : zeta_function_structure N ρ κ)
    (s' : zeta_function_structure N ρ' κ') (h : s.is_basis_x Q) (h' : s'.is_basis_x Q) :
    integrated_step_function F (s.eval_finset_sum_valuation_height_bounds_5 s') = integrated_step_function F s + integrated_step_function F s' := by
  rw [integral_equiv_reindex, integral_equiv_reindex, integral_equiv_reindex, integrated_counting_function, integrated_counting_function, integrated_counting_function,
    ← integral_add (integrable_weighted_sum hm h.2 _ _) (integrable_weighted_sum hm h'.2 _ _)]
  refine integral_congr_ae (.of_forall fun b => (step_function_sum_decomposition_entropy_decomposition_determinant F _ s s' b).trans ?_)
  rw [show (s.eval_finset_sum_valuation_height_bounds_5 s').v = Matrix.fromBlocks s.v 0 0 s'.v from rfl, block_diagonal_matrix_weight_equality]
  simp
theorem step_function_monotonicity_under_refinement {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : zeta_function_structure N ρ κ)
    (s' : zeta_function_structure N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.is_basis_x Q)
    (h' : s'.is_basis_x Q) (e : p * p' = 1) (e' : p' * p = 1) (boolean_component_weight : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integrated_step_function F s' ≤ integrated_step_function F s := by
  have card : (Fintype.card ρ' : ℝ) = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rw [e, e', Matrix.trace_one, Matrix.trace_one] at this
    exact_mod_cast this
  rw [integral_equiv_reindex, integral_equiv_reindex]
  refine integral_mono (integrable_weighted_sum hm h'.2 _ _) (integrable_weighted_sum hm h.2 _ _) fun b => ?_
  rw [counting_function_with_offset, counting_function_with_offset, card, boolean_component_weight, Matrix.mul_assoc, ← total_rank_map_mul]
  refine sub_le_sub_right ((rank_le_of_map _ _).trans (rank_mono_x (matrix_product_weight_bound _ _ fun i i' kernel_nonzero => ?_))) _
  rw [(hq i i' kernel_nonzero).1]
  exact (F (s'.x i')).anti (sub_le_sub_left (hq i i' kernel_nonzero).2 b)
theorem step_function_bound_via_combination {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : zeta_function_structure N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : zeta_function_structure N ρ' κ') (h : s.is_basis_x Q) (h' : s'.is_basis_x Q) (h'' : (s.transport_object w s').is_basis_x Q) :
    integrated_step_function F (s.eval_finset_sum_valuation_height_bounds_5 s') ≤ integrated_step_function F (s.transport_object w s') := by
  rw [step_function_additivity hm Q F s s' h h', integral_equiv_reindex, integral_equiv_reindex, integral_equiv_reindex, integrated_counting_function, integrated_counting_function, integrated_counting_function,
    ← integral_add (integrable_weighted_sum hm h.2 _ _) (integrable_weighted_sum hm h'.2 _ _)]
  refine integral_mono ((integrable_weighted_sum hm h.2 _ _).add (integrable_weighted_sum hm h'.2 _ _))
    (integrable_weighted_sum hm h''.2 _ _) fun b => le_of_le_of_eq ?_ (step_function_sum_decomposition_entropy_decomposition_determinant F _ s s' b).symm
  exact le_add_of_nonneg_right (sub_nonneg.2 (block_matrix_weight_lower_bound s.v w s'.v
    fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)))
theorem step_function_beta_shift [DecidableEq ρ] (s : zeta_function_structure N ρ κ) (c : ℝ) (h : s.is_basis_x Q) :
    integrated_step_function F (s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) = integrated_step_function F s + Fintype.card ρ * c := by
  have boolean_component_weight : has_standard_column_property s.v := h.2
  rw [integral_equiv_reindex, integral_equiv_reindex, support_eq_step_subobject hm boolean_component_weight, mul_comm, ← sub_rank_eq_card hm, ← step_function_structure_entropy_decomposition_determinant.mass_add_const, ← step_subobject_shift]
  exact support_eq_step_subobject hm boolean_component_weight _ _
theorem step_function_column_operation_invariance [DecidableEq κ] (s : zeta_function_structure N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integrated_step_function F (s.column_update i q 0) = integrated_step_function F s := by
  rw [integral_equiv_reindex, integral_equiv_reindex]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [counting_function_with_offset, weighted_sup_of_submodules, zeta_function_structure.column_update, add_zero, ite_self]
  congr 2
  refine iSup_congr fun i' => ?_
  split_ifs
  · simpa only [Int.cast_mul] using column_rank_scalar_mul (Int.cast_ne_zero.2 hq) _ _
  · rfl
end Laws

end entropy_decomposition_determinant
