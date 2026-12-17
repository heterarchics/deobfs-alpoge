module
public import Proofs.step_function_error
public import Proofs.finset_update_setoid_complement

@[expose] public section

open Set
noncomputable section
namespace entropy_decomposition_determinant.step_function_integral
open path_x
set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : path_x N} {Y Y' : tree_node_tree_pullback_submodule N}

def weighted_step_function (I : Finset N) (x : path_x N) (t : ℝ) : ℝ := main_entropy_bound_existence I (x.for_large_Z_power I t)

theorem eq_step_function (x : path_x N) (I : Finset N) : x.threshold_time I = inverse_level_set_sup (weighted_step_function I x) := rfl

theorem antitone_on_interval (h : x.is_valid_path I) : step_function_properties_step_function_integral (main_entropy_bound_existence I (rescaled_eta I)) (weighted_step_function I x) where
  anti _ _ hst := antitone_in_Y I (eval_monotone_step_function_integral h hst)
  left t := by
    obtain ⟨ε, hε, hs⟩ := h.left t
    exact ⟨ε, hε, fun s hs' => by simp only [weighted_step_function, path_x.for_large_Z_power, hs s hs']⟩
  low :=
    let ⟨a, ha⟩ := h.low
    ⟨a, fun t ht => by simp [weighted_step_function, path_x.for_large_Z_power, le_bot_iff.1 ((h.mono ht).trans ha.le)]⟩
  high :=
    let ⟨b, hb⟩ := h.high
    ⟨b, fun t ht => by simp [weighted_step_function, path_x.for_large_Z_power, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_eq_zero_adapted_process_renaming]⟩

theorem integral_congruence_on_interval {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (main_entropy_bound_existence I (rescaled_eta I)), u r = v r) :
    ∫ r in (0 : ℝ)..main_entropy_bound_existence I (rescaled_eta I), u r = ∫ r in (0 : ℝ)..main_entropy_bound_existence I (rescaled_eta I), v r := by
  simp only [intervalIntegral.integral_of_le (weight_nonneg_entropy_decomposition_determinant I (rescaled_eta I))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr => h r hr

section step_finite_decomposition
variable {r : ℝ}

theorem scaled_derivative_linearity (x : path_x N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.scaling ξ).threshold_time I r = ξ * x.threshold_time I r :=
  by
  open Pointwise in
  have e : {t | r ≤ main_entropy_bound_existence I ((x.scaling ξ).for_large_Z_power I t)} = ξ • {t | r ≤ main_entropy_bound_existence I (x.for_large_Z_power I t)} := by
    ext t
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', path_x.for_large_Z_power, path_x.scaling, div_eq_inv_mul]
  show sSup {t | r ≤ main_entropy_bound_existence I ((x.scaling ξ).for_large_Z_power I t)} = ξ * sSup {t | r ≤ main_entropy_bound_existence I (x.for_large_Z_power I t)}
  open Pointwise in rw [e, Real.sSup_smul_of_nonneg hξ.le, smul_eq_mul]

theorem lift_adds_to_derivative (h : x.is_valid_path I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (main_entropy_bound_existence I (rescaled_eta I))) :
    (x.lift ϱ I).threshold_time I r = ϱ + x.threshold_time I r := by
  rw [eq_step_function, eq_step_function]
  refine inverse_level_set_eq_when_monotone fun t => ?_
  show r ≤ main_entropy_bound_existence I ((x.lift ϱ I).for_large_Z_power I t) ↔ _
  rw [lift_eval_shift]
  exact ((antitone_on_interval h).inverse_galoisian_error hr (t - ϱ)).symm.trans sub_le_iff_le_add'

theorem step_function_derivative_is_level {a : ℝ} (h : ∀ t, x.for_large_Z_power I t = if t ≤ a then rescaled_eta I else ⊤)
    (hr : r ∈ Ioc 0 (main_entropy_bound_existence I (rescaled_eta I))) : x.threshold_time I r = a := by
  rw [eq_step_function]
  refine inverse_level_set_eq_when_monotone fun t => ?_
  simp only [weighted_step_function, h]
  split_ifs with ht <;> simp [ht, top_eq_zero_adapted_process_renaming, hr.1, hr.2]

theorem indicator_derivative_is_step (h : Y.is_pull_family I) (hr : r ∈ Ioc 0 (main_entropy_bound_existence I (rescaled_eta I))) :
    (F Y).threshold_time I r = if r ≤ main_entropy_bound_existence I Y then 1 else 0 := by
  rw [eq_step_function]
  refine inverse_level_set_eq_when_monotone fun t => ?_
  simp only [weighted_step_function, F_eval_piecewise h]
  split_ifs <;> (try rw [top_eq_zero_adapted_process_renaming]) <;> constructor <;> intro <;> linarith [hr.1, hr.2]

theorem move_preserves_step_function_integral {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) : (x.move g).threshold_time I = x.threshold_time I := by
  funext r
  simp only [path_x.threshold_time, move_eval_commutes hg, (hg.renaming_preserves_measure (adapted_x x I _)).2]

end step_finite_decomposition

theorem derivative_of_zero_is_zero (x : path_x N) : pairing_formula_via_coefficients I x zero_2 = 0 := by
  have hz : ∀ r ∈ Ioc 0 (main_entropy_bound_existence I (rescaled_eta I)), x.threshold_time I r * (zero_2 : path_x N).threshold_time I r = 0 :=
    fun r hr => by rw [step_function_derivative_is_level (a := 0) eval_piecewise hr, mul_zero]
  show ∫ r in (0 : ℝ)..main_entropy_bound_existence I (rescaled_eta I), x.threshold_time I r * (zero_2 : path_x N).threshold_time I r = 0
  rw [integral_congruence_on_interval hz]
  simp

theorem derivative_difference_on_interval (h : Y.is_pull_family I) (le : Y ≤ Y') : pairing_formula_via_coefficients I (F Y) (F Y') = main_entropy_bound_existence I Y' := by
  have h' : Y'.is_pull_family I := le_trans h le
  have hc : main_entropy_bound_existence I Y' ≤ main_entropy_bound_existence I Y := antitone_in_Y I le
  have key : ∀ r ∈ Ioc 0 (main_entropy_bound_existence I (rescaled_eta I)),
      (F Y).threshold_time I r * (F Y').threshold_time I r = (Iic (main_entropy_bound_existence I Y')).indicator 1 r := fun r hr => by
    rw [indicator_derivative_is_step h hr, indicator_derivative_is_step h' hr, indicator_apply]
    split_ifs <;> simp_all <;> linarith
  show ∫ r in (0 : ℝ)..main_entropy_bound_existence I (rescaled_eta I), (F Y).threshold_time I r * (F Y').threshold_time I r = _
  rw [integral_congruence_on_interval key, intervalIntegral.integral_of_le (weight_nonneg_entropy_decomposition_determinant _ _),
    MeasureTheory.integral_indicator_one measurableSet_Iic,
    MeasureTheory.measureReal_restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (hc.trans (antitone_in_Y I h)),
    Real.volume_real_Ioc_of_le (weight_nonneg_entropy_decomposition_determinant _ _), sub_zero]

theorem derivative_additive_on_disjoint (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') (t : ℝ) :
    weighted_step_function (I ∪ I') (x.add x') t = weighted_step_function I x t + weighted_step_function I' x' t := by
  simp only [weighted_step_function, add_eval_inf h h' hd, weight_additive_disjoint hd (adapted_x _ _ _) (adapted_x _ _ _)]

theorem integral_additive_on_disjoint_union (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    pairing_formula_via_coefficients (I ∪ I') (x.add x') (x.add x') = pairing_formula_via_coefficients I x x + pairing_formula_via_coefficients I' x' x' :=
  (antitone_on_interval h).integral_additive_under_pointwise_sum (antitone_on_interval h') (antitone_on_interval (h.add h' hd)) (derivative_additive_on_disjoint h h' hd)

theorem eval_monotone_across_disjoint (h : x.is_valid_path I) (h' : x'.is_valid_path I) (hd : Disjoint I D) (hc : comparable_admissible_path_inner_product (I ∪ D) x x')
    (hD : main_entropy_bound_existence D (rescaled_eta D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.for_large_Z_power I s ≤ x'.for_large_Z_power I t := by
  have hxs : x.for_large_Z_power (I ∪ D) s = x.for_large_Z_power I s ⊓ rescaled_eta D := by simp [eval_union_disjoint h hd, eval_piecewise, hs]
  have hxt : x'.for_large_Z_power (I ∪ D) t = x'.for_large_Z_power I t := by simp [eval_union_disjoint h' hd, eval_piecewise, ht]
  rcases hc.2.2 s t with hle | hle <;> rw [hxs, hxt] at hle
  · exact disjoint_le_from_inf (adapted_x _ _ _) (adapted_x _ _ _) hd hle
  ·
    have hIE : rescaled_eta I ≤ rescaled_eta D := le_trans (le_trans (adapted_x x' I t) hle) inf_le_right
    have e := weight_additive_disjoint hd (Y := rescaled_eta I) (Y' := rescaled_eta D) le_rfl le_rfl
    rw [inf_eq_left.2 hIE, subset_indep Finset.subset_union_left (Y := rescaled_eta I) le_rfl] at e
    exact absurd (by linarith) hD

theorem relation_symmetric_step_function_integral (h : comparable_admissible_path_inner_product I x x') : comparable_admissible_path_inner_product I x' x := by
  exact ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem eval_invariant_on_union (h : x.is_valid_path I) (h' : x'.is_valid_path I) (hd : Disjoint I D) (hc : comparable_admissible_path_inner_product (I ∪ D) x x') :
    pairing_formula_via_coefficients (I ∪ D) x x' = pairing_formula_via_coefficients I x x' := by
  have ackermann_13 : 0 ≤ main_entropy_bound_existence D (rescaled_eta D) := weight_nonneg_entropy_decomposition_determinant _ _
  have hf : ∀ s, weighted_step_function D zero_2 s = if s ≤ 0 then main_entropy_bound_existence D (rescaled_eta D) else 0 := fun s => by
    split_ifs with hs <;> simp [weighted_step_function, eval_piecewise, hs, top_eq_zero_adapted_process_renaming]
  have hg : ∀ y : path_x N, y.is_valid_path I → ∀ s, weighted_step_function (I ∪ D) y s = weighted_step_function I y s + weighted_step_function D zero_2 s :=
    fun y hy s => by
    simp only [weighted_step_function, eval_union_disjoint hy hd, weight_additive_disjoint hd (adapted_x _ _ _) (adapted_x _ _ _)]
  have z_decomposition := derivative_of_zero_is_zero (I := D) (zero_2 : path_x N)
  simp only [path_x.pairing_formula_via_coefficients, eq_step_function] at z_decomposition ⊢
  have hz := antitone_on_interval (x := zero_2) (I := D) monotone_on_empty
  rw [step_function_properties_step_function_integral.integral_additive_under_min_decomposition (antitone_on_interval h) (antitone_on_interval h') hz hz (antitone_on_interval (h.support_mono_union Finset.subset_union_left))
    (antitone_on_interval (h'.support_mono_union Finset.subset_union_left)) ?_, z_decomposition, add_zero]
  intro s t
  rw [hg x h, hg x' h', hf, hf]
  rcases eq_or_ne (main_entropy_bound_existence D (rescaled_eta D)) 0 with hF | hF
  · simp [hF]
  by_cases hs : s ≤ 0 <;> by_cases ht : t ≤ 0 <;> simp only [hs, ht, ↓reduceIte, weighted_step_function, min_def] <;>
    split_ifs <;> first
    | linarith
    | linarith [antitone_in_Y I (eval_monotone_across_disjoint h h' hd hc hF hs ht)]
    | linarith [antitone_in_Y I (eval_monotone_across_disjoint h' h hd (relation_symmetric_step_function_integral hc) hF ht hs)]

theorem integral_invariant_under_domain_extension (h : x.is_valid_path I) (h' : x'.is_valid_path I) (le : I ⊆ I') (hc : comparable_admissible_path_inner_product I' x x') :
    pairing_formula_via_coefficients I' x x' = pairing_formula_via_coefficients I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact eval_invariant_on_union h h' Finset.disjoint_sdiff hc

theorem implies_refl_public (h : x.is_valid_path I) : comparable_admissible_path_inner_product I x x := by
  exact ⟨h, h, fun s t => (le_total s t).imp (eval_monotone_step_function_integral h ·) (eval_monotone_step_function_integral h ·)⟩

theorem zero_eval_implies_trivial (h : x.is_valid_path I) (h₀ : pairing_formula_via_coefficients I x x = 0) : x = zero_2 := by
  obtain ⟨hp, hn⟩ := (antitone_on_interval h).zero_integral_implies_trivial_function h₀
  funext t
  by_cases ht : t ≤ 0
  · have e : rescaled_eta I = x.for_large_Z_power I t := antisymm_adapted_process_renaming le_rfl (adapted_x x I t) (hn t ht).ge
    rw [h.neg t ht, ← e, inf_eq_bot_2]
    simp [path_x.zero_2, path_x.F, ht]
  · have ht' : 0 < t := not_le.1 ht
    rw [← restriction_eq_on_I h ht', antisymm_adapted_process_renaming (adapted_x x I t) le_top (by rw [top_eq_zero_adapted_process_renaming]; exact (hp t ht').le)]
    simp [path_x.zero_2, path_x.F, ht]

end entropy_decomposition_determinant.step_function_integral
