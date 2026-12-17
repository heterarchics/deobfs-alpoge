module
public import Proofs.counting_function_matrix
import Proofs.antitone_step_function_integral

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

theorem eval_eq_integral_decomposition {N : Type} [class_with_size_at_least_two N] [DecidableEq N] (F : path_x N → M.F) (s : zeta_measure_structure N ρ κ) :
    integrated_step_function F s = integrated_counting_function s.v (fun i => F (s.x i)) s.β := by
  have e : Fintype.ofFinite ρ = ‹Fintype ρ› := Subsingleton.elim _ _
  unfold integrated_step_function
  rw [dif_pos (Finite.of_fintype ρ), e]
  rfl

private theorem one_is_id (U : M.Sub Unit) : matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun _ : Unit => (1 : K)) U = U :=
  Subtype.ext <| Submodule.ext fun x => by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_smul_map_unit]
    refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨x (), h, funext fun _ => (one_smul _ _).symm⟩⟩
    rw [e]; simpa using hw

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.lift_sum_formula = 1) (boolean_component_weight : has_standard_column_property v)
include hm boolean_component_weight
theorem integrable_of (y : κ → M.F) (β : κ → ℝ) : Integrable (counting_function_with_offset v y β) := by
  rw [volume_function_step_formula hm boolean_component_weight]; exact step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_3 _
theorem scalar_shift (y : κ → M.F) (β : κ → ℝ) : integrated_counting_function v y β = integrated_counting_function v (fun i => (y i).translate_step (β i)) 0 := by
  simp only [integrated_counting_function, counting_function_with_offset, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, Pi.zero_apply, sub_zero]
theorem lipschitz_bound_entropy_decomposition_determinant (y y' : κ → M.F) (β : κ → ℝ) : |integrated_counting_function v y β - integrated_counting_function v y' β| ≤ ∑ i, dist (y i) (y' i) := by
  have key : ∀ z z' : κ → M.F, integrated_counting_function v z 0 - integrated_counting_function v z' 0 ≤ ∑ i, dist (z i) (z' i) := fun z z' => by
    have int := fun i (_ : i ∈ Finset.univ) => step_function_structure_entropy_decomposition_determinant.rel_integrable (z i) (z' i)
    rw [integrated_counting_function, integrated_counting_function, ← integral_sub (integrable_of hm boolean_component_weight z 0) (integrable_of hm boolean_component_weight z' 0)]
    calc _ ≤ ∫ b, ∑ i, valued_lattice.rel ((z i).step b) ((z' i).step b) :=
          integral_mono ((integrable_of hm boolean_component_weight z 0).sub (integrable_of hm boolean_component_weight z' 0))
            (integrable_finsetSum _ int) fun b => by
              simpa [counting_function_with_offset] using
                norm_diff_bound_by_rel_sum v (fun i => (z i).step b) fun i => (z' i).step b
      _ = ∑ i, ∫ b, valued_lattice.rel ((z i).step b) ((z' i).step b) := integral_finsetSum _ int
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
          step_function_structure_entropy_decomposition_determinant.rel_integral_bounded_by_dist (finite_strict_complete_distance.val_eq_M_val.trans hm) (z i) (z' i)
  have h := fun y y' : κ → M.F => key (fun i => (y i).translate_step (β i)) fun i => (y' i).translate_step (β i)
  simp only [step_function_structure_entropy_decomposition_determinant.dist_preserved_under_step_map, ← scalar_shift hm boolean_component_weight] at h
  exact abs_sub_le_iff.2 ⟨h y y', by simpa only [dist_comm] using h y' y⟩
theorem weighted_sum_homogeneous (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    integrated_counting_function v (fun i => ξ • y i) (fun i => ξ * β i) = ξ * integrated_counting_function v y β := by
  rw [eq_shifted_step_val hm boolean_component_weight, eq_shifted_step_val hm boolean_component_weight, shifted_family_scalar_compat, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition]
theorem convex_on_univ (y : κ → M.F) : ConvexOn ℝ Set.univ (integrated_counting_function v y) := by
  refine ⟨convex_univ, fun β _ β' _ s t hs ht hst => ?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp_all
  rcases ht.eq_or_lt with rfl | ht
  · simp_all
  lift s to ℝ≥0 using hs.le
  lift t to ℝ≥0 using ht.le
  have := step_function_structure_entropy_decomposition_determinant.monotone_in_step_orthogonal_pair_lattice_steps
    (shifted_family_convex_subadditivity boolean_component_weight y β β' (by exact_mod_cast hs.ne') (by exact_mod_cast ht.ne') hst)
  rwa [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, step_function_structure_entropy_decomposition_determinant.rho_uniform_decomposition, ← eq_shifted_step_val hm boolean_component_weight, ← eq_shifted_step_val hm boolean_component_weight,
    ← eq_shifted_step_val hm boolean_component_weight] at this
end

theorem binary_max_integral_formula (hm : M.lift_sum_formula = 1) (y y' : M.F) (ϑ : ℝ) :
    integrated_counting_function (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ∫ p, max p.1 (p.2 + ϑ) ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure y y' := by
  have boolean_component_weight : has_standard_column_property (ρ := Unit) (κ := Bool) fun _ _ => 1 := fun _ => ⟨true, fun _ => by simp⟩
  set J := step_subobject boolean_component_weight (fun b => if b then y' else y) fun b => if b then ϑ else 0
  have hw : ∀ b, J.step b = y.step b ⊔ y'.step (b - ϑ) := fun b => by
    refine (step_subobject_eval boolean_component_weight _ _ b).trans ?_
    simp [weighted_sup_of_submodules, iSup_bool_eq, one_is_id, sup_comm]
  have hmax : Measurable fun p : ℝ × ℝ => max p.1 (p.2 + ϑ) := by fun_prop
  have hl : J.measure_m_equals_opaque_constant = (step_function_structure_entropy_decomposition_determinant.joint_step_measure y y').map fun p => max p.1 (p.2 + ϑ) := step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness J fun a => by
    have e : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) ⁻¹' Set.Ici a =
        Set.Ici a ×ˢ Set.univ ∪ Set.univ ×ˢ Set.Ici (a - ϑ) := by
      ext p; simp [le_max_iff]
    have u := measureReal_union_add_inter (μ := step_function_structure_entropy_decomposition_determinant.joint_step_measure y y') (s := Set.Ici a ×ˢ Set.univ)
      (t := Set.univ ×ˢ Set.Ici (a - ϑ)) (MeasurableSet.univ.prod measurableSet_Ici)
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter, step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula, step_function_structure_entropy_decomposition_determinant.joint_measure_marginal_fst,
      step_function_structure_entropy_decomposition_determinant.joint_measure_marginal_snd] at u
    rw [map_measureReal_apply hmax measurableSet_Ici, e, hw]
    linarith [valued_lattice.val_add_modular (y.step a) (y'.step (a - ϑ))]
  rw [eq_shifted_step_val hm boolean_component_weight, step_function_structure_entropy_decomposition_determinant.step_mean, hl]
  exact integral_map hmax.aemeasurable measurable_id.aestronglyMeasurable
theorem identity_matrix_entropy_decomposition_determinant [DecidableEq ρ] (hm : M.lift_sum_formula = 1) (y : ρ → M.F) (β : ρ → ℝ) :
    integrated_counting_function (1 : Matrix ρ ρ ℤ) y β = ∑ j, ((y j).step_mean + β j) := by
  have e : ∀ j, (y j).step_mean + β j = ∫ b, (val (((y j).translate_step (β j)).step b) -
      if b < 0 then lift_sum_formula (M.Sub Unit) else 0) := fun j => by
    rw [← step_function_structure_entropy_decomposition_determinant.as_integral_orthogonal_pair_lattice_steps, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, finite_strict_complete_distance.val_eq_M_val, hm, mul_one]
  simp only [e, integrated_counting_function]
  rw [← integral_finsetSum _ fun j _ => step_function_structure_entropy_decomposition_determinant.step_function_integrable_orthogonal_pair_lattice_steps_3 _]
  congr 1; funext b
  simp only [counting_function_with_offset, identity_matrix_map_norm_sum, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_eq_M_val, hm,
    Finset.sum_sub_distrib]
  split_ifs <;> simp

theorem tendsto_step_functional {I : Type*} (l : Filter I) {A : Type} (M : I → finite_strict_complete_distance.{u} K) (hM : ∀ i, (M i).lift_sum_formula = 1)
    (y : ∀ i, A → (M i).F) (N : finite_strict_complete_distance.{u} K) (hN : N.lift_sum_formula = 1) (z : A → N.F) (le_add_dup : ∀ a b, (z a).measure_m_equals_opaque_constant {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Option A) (β : κ → ℝ),
      has_standard_column_property v → Tendsto (fun i => integrated_counting_function v (fun k => (a k).elim 0 (y i)) β) l
        (𝓝 (integrated_counting_function v (fun k => (a k).elim 0 z) β)))
    (v : Matrix ρ κ ℤ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules v fun k => (a k).elim ⊤ (step_sub_unit (y i)))) l
      (𝓝 (finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules v fun k => (a k).elim ⊤ (step_sub_unit z)))) := by
  classical
  let a' : κ → Option A := fun k => (a k).map Prod.fst
  let β : κ → ℝ := fun k => (a k).elim 1 fun p => -p.2
  have e0 : ∀ {L : finite_strict_complete_distance.{u} K} (w : A → L.F),
      finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules v fun k => (a k).elim ⊤ (step_sub_unit w)) =
      discrete_step_function v (fun k => (a' k).elim 0 w) β 0 := fun w => by
    unfold discrete_step_function
    congr 2
    funext k
    simp only [a', β]
    cases a k <;> simp [step_sub_unit, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  have hI : ∀ {L : finite_strict_complete_distance.{u} K} (hL : L.lift_sum_formula = 1) (w : A → L.F) (s t : ℝ),
      ∫ r in s..t, discrete_step_function v (fun k => (a' k).elim 0 w) β r = (t - s) * Fintype.card ρ -
        (integrated_counting_function (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
                                      (Sum.elim β fun _ => t) -
          integrated_counting_function (Matrix.fromCols v 1) (fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
            (Sum.elim β fun _ => s)) :=
    fun hL w s t => integral_step_function_formula_matrix_rank_step_function_3 (y := fun k => (Sum.elim a' (fun _ : ρ => none) k).elim 0 w)
      hL v (fun _ => rfl) β s t
  simp only [e0]
  refine antitone_integral_limit_at_zero_matrix_rank_step_function_3 (g := fun i => discrete_step_function v (fun k => (a' k).elim 0 (y i)) β)
    (G := discrete_step_function v (fun k => (a' k).elim 0 z) β) (fun i => antitone_matrix_rank_step_function _ _ _) (antitone_matrix_rank_step_function _ _ _)
    (continuous_at_matrix_rank_step_function _ _ _ fun k => ?_) fun s t => ?_
  · simp only [a', β]
    cases a k with
    | none =>
      refine ContinuousAt.congr (f := fun _ => val (⊤ : N.Sub Unit)) continuousAt_const ?_
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) - 1 < 0 by norm_num)] with c hc
      simp [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, (Set.mem_Iio.1 hc).le]
    | some p => simpa using step_function_structure_entropy_decomposition_determinant.step_continuous_at_nonjump (z p.1) (le_add_dup p.1 p.2)
  · simp only [hI (hM _), hI hN]
    have hu := from_cols_preserves_condition (ρ := ρ) v
    exact ((h _ _ _ hu).sub (h _ _ _ hu)).const_sub _

section Laws
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {M : finite_strict_complete_distance.{u} ℚ} (hm : M.lift_sum_formula = 1) (Q : path_x N → Prop)
  (F : path_x N → M.F)
include hm

omit hm [Fintype κ] [DecidableEq N] in
private theorem coproduct_step_decomposition {ρ' κ' : Type} [Fintype ρ'] (t : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℤ) (s : zeta_measure_structure N ρ κ)
    (s' : zeta_measure_structure N ρ' κ') (b : ℝ) : counting_function_with_offset t (fun i => F (Sum.elim s.x s'.x i)) (Sum.elim s.β s'.β) b =
      counting_function_with_offset s.v (fun i => F (s.x i)) s.β b + counting_function_with_offset s'.v (fun i => F (s'.x i)) s'.β b +
        (finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules t fun i => (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)) -
          (finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules s.v fun i => (F (s.x i)).step (b - s.β i)) +
            finite_strict_complete_distance.theta_log_map (weighted_sup_of_submodules s'.v fun i => (F (s'.x i)).step (b - s'.β i)))) := by
  simp only [counting_function_with_offset, Fintype.card_sum, Nat.cast_add]
  split_ifs <;> ring

theorem eval_additive_on_disjoint {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : zeta_measure_structure N ρ κ)
    (s' : zeta_measure_structure N ρ' κ') (h : s.is_basis_x Q) (h' : s'.is_basis_x Q) :
    integrated_step_function F (s.height_sum_le_bounded_arithmetic_instances_3 s') = integrated_step_function F s + integrated_step_function F s' := by
  simp only [eval_eq_integral_decomposition, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, integrated_counting_function]
  rw [← integral_add (integrable_of hm h.2 _ _) (integrable_of hm h'.2 _ _)]
  congr 1; funext b
  rw [coproduct_step_decomposition, block_diag_matrix_norm_eq]
  simp
theorem eval_monotone_under_refinement {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : zeta_measure_structure N ρ κ)
    (s' : zeta_measure_structure N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ) (q : Matrix κ κ' ℤ) (h : s.is_basis_x Q)
    (h' : s'.is_basis_x Q) (e : p * p' = 1) (e' : p' * p = 1) (boolean_component_weight : s'.v = p * s.v * q)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : integrated_step_function F s' ≤ integrated_step_function F s := by
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    simpa using (LinearEquiv.ofLinear (Matrix.toLin' p') (Matrix.toLin' p)
      (by rw [← Matrix.toLin'_mul, e', Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, e, Matrix.toLin'_one])).finrank_eq
  have hp : matrix_map_int_to_ring ℚ p' * matrix_map_int_to_ring ℚ p = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    (by rw [e']; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [eval_eq_integral_decomposition, eval_eq_integral_decomposition]
  refine integral_mono (integrable_of hm h'.2 _ _) (integrable_of hm h.2 _ _) fun b => ?_
  simp only [counting_function_with_offset, hc]
  refine sub_le_sub_right ?_ _
  rw [boolean_component_weight, Matrix.mul_assoc, ← rank_map_mul_matrix, rank_map_eq_of_split hp]
  refine rank_monotone_in_naturals (matrix_product_map_le _ _ fun i i' kernel_nonzero => ?_)
  obtain ⟨hx, hβ⟩ := hq i i' kernel_nonzero
  rw [hx]; exact (F _).anti (by linarith)
theorem eval_bound_under_merge {ρ' κ' : Type} [DecidableEq ρ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] (s : zeta_measure_structure N ρ κ)
    (w : Matrix ρ κ' ℤ) (s' : zeta_measure_structure N ρ' κ') (h : s.is_basis_x Q) (h' : s'.is_basis_x Q) (h'' : (s.extract_fin_option w s').is_basis_x Q) :
    integrated_step_function F (s.height_sum_le_bounded_arithmetic_instances_3 s') ≤ integrated_step_function F (s.extract_fin_option w s') := by
  rw [eval_additive_on_disjoint hm Q F s s' h h']
  simp only [eval_eq_integral_decomposition, zeta_measure_structure.extract_fin_option, integrated_counting_function]
  rw [← integral_add (integrable_of hm h.2 _ _) (integrable_of hm h'.2 _ _)]
  refine integral_mono ((integrable_of hm h.2 _ _).add (integrable_of hm h'.2 _ _))
    (integrable_of hm h''.2 _ _) fun b => ?_
  have := block_matrix_norm_lower_bound s.v w s'.v fun i =>
    (F (Sum.elim s.x s'.x i)).step (b - Sum.elim s.β s'.β i)
  simp only [Sum.elim_inl, Sum.elim_inr] at this
  simp only [coproduct_step_decomposition]
  linarith
theorem eval_shift_by_constant [DecidableEq ρ] (s : zeta_measure_structure N ρ κ) (c : ℝ) (h : s.is_basis_x Q) :
    integrated_step_function F (s.replace_coefficients_basis_system_property_preservation fun i => s.β i + c) = integrated_step_function F s + Fintype.card ρ * c := by
  have boolean_component_weight : has_standard_column_property s.v := h.2
  rw [eval_eq_integral_decomposition, eval_eq_integral_decomposition]
  simp only [zeta_measure_structure.replace_coefficients_basis_system_property_preservation]
  rw [eq_shifted_step_val hm boolean_component_weight, eq_shifted_step_val hm boolean_component_weight, shifted_family_translation_invariance, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, finite_strict_complete_distance.entropy_sub_fintype_card, hm]
  ring
theorem eval_invariant_under_column_op [DecidableEq κ] (s : zeta_measure_structure N ρ κ) (i : κ) (q : ℤ) (hq : q ≠ 0) :
    integrated_step_function F (s.column_update i q 0) = integrated_step_function F s := by
  have e : ∀ U : κ → M.Sub Unit, weighted_sup_of_submodules (s.column_update i q 0).v U = weighted_sup_of_submodules s.v U := fun U => by
    unfold weighted_sup_of_submodules
    refine iSup_congr fun k => ?_
    by_cases hk : k = i
    · subst hk
      simpa [zeta_measure_structure.column_update] using scalar_mul_invariant (Int.cast_ne_zero.2 hq) (fun j => (s.v j k : ℚ)) (U k)
    · simp [zeta_measure_structure.column_update, hk]
  simp only [eval_eq_integral_decomposition, integrated_counting_function, counting_function_with_offset, e]
  simp [zeta_measure_structure.column_update]
end Laws

end entropy_decomposition_determinant
