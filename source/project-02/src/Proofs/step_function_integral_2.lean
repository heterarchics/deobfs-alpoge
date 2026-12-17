module

public import Proofs.step_function_inverse_level
public import Proofs.piecewise_update_adapted

@[expose] public section

open Set
noncomputable section
namespace entropy_decomposition_determinant.step_function_integral
open path_2
set_option linter.unusedSectionVars false
variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I I' D : Finset N} {x x' y y' : path_2 N} {Y Y' : tree_node_tree_pullback_submodule N}

def invariant_extends_to_all_levels (I : Finset N) (x : path_2 N) (t : ℝ) : ℝ := transition_coefficient_transition_coefficients I (x.mv_to_adjoin I t)

theorem eq_step_function (x : path_2 N) (I : Finset N) : x.step_three I = inverse_level_set_sup (invariant_extends_to_all_levels I x) := rfl

theorem thresholded_supremum_function (h : x.is_valid_path I) : step_function_properties_step_function_integral (transition_coefficient_transition_coefficients I (submodule_family_from_aux I)) (invariant_extends_to_all_levels I x) where
  anti _ _ st := entropy_antitone_in_partition I (restriction_monotone_step_function_integral h st)
  left t := (h.left t).imp fun _ of_target => ⟨of_target.1, fun s hs => by rw [invariant_extends_to_all_levels, invariant_extends_to_all_levels, path_2.mv_to_adjoin, of_target.2 s hs, path_2.mv_to_adjoin]⟩
  low := h.low.imp fun a ha t ht => by
    rw [invariant_extends_to_all_levels, path_2.mv_to_adjoin, le_bot_iff.1 ((h.mono ht).trans_eq ha), bot_sup_eq]
  high := h.high.imp fun b hb t ht => by
    rw [invariant_extends_to_all_levels, path_2.mv_to_adjoin, top_le_iff.1 (hb.ge.trans (h.mono ht)), top_sup_eq, entropy_of_top_partition_zero]

theorem integral_congr_on_Ioc {u v : ℝ → ℝ} (h : ∀ r ∈ Ioc 0 (transition_coefficient_transition_coefficients I (submodule_family_from_aux I)), u r = v r) :
    ∫ r in (0 : ℝ)..transition_coefficient_transition_coefficients I (submodule_family_from_aux I), u r = ∫ r in (0 : ℝ)..transition_coefficient_transition_coefficients I (submodule_family_from_aux I), v r :=
  intervalIntegral.integral_congr_ae (.of_forall fun r hr => h r (by rwa [uIoc_of_le (nonneg_ultrafilter_limit_functionals_2 _ _)] at hr))

section step_finite_decomposition
variable {r : ℝ}

theorem scales_linearly (x : path_2 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) : (x.loc_scale ξ).step_three I r = ξ * x.step_three I r := by
  rw [path_2.step_three, path_2.step_three, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem lift_adds_constant (h : x.is_valid_path I) (ϱ : ℝ) (hr : r ∈ Ioc 0 (transition_coefficient_transition_coefficients I (submodule_family_from_aux I))) :
    (x.lift ϱ I).step_three I r = ϱ + x.step_three I r :=
  inverse_level_set_eq_when_monotone (e := invariant_extends_to_all_levels I (x.lift ϱ I)) fun t => by
    rw [invariant_extends_to_all_levels, lift_restriction_shift, ← sub_le_iff_le_add', eq_step_function, (thresholded_supremum_function h).inverse_level_set_galois hr, invariant_extends_to_all_levels]

theorem step_function_constant_below_threshold {a : ℝ} (h : ∀ t, x.mv_to_adjoin I t = if t ≤ a then submodule_family_from_aux I else ⊤)
    (hr : r ∈ Ioc 0 (transition_coefficient_transition_coefficients I (submodule_family_from_aux I))) : x.step_three I r = a :=
  inverse_level_set_eq_when_monotone (e := invariant_extends_to_all_levels I x) fun t => by
    rw [invariant_extends_to_all_levels, h]
    split_ifs with ht
    · exact iff_of_true hr.2 ht
    · exact iff_of_false (by rw [entropy_of_top_partition_zero]; exact hr.1.not_ge) ht

theorem indicator_function_step_function_integral (h : Y.is_pull_family I) (hr : r ∈ Ioc 0 (transition_coefficient_transition_coefficients I (submodule_family_from_aux I))) :
    (F Y).step_three I r = if r ≤ transition_coefficient_transition_coefficients I Y then 1 else 0 :=
  inverse_level_set_eq_when_monotone (e := invariant_extends_to_all_levels I (F Y)) fun t => by
    rw [invariant_extends_to_all_levels, F_restriction_formula h]
    split_ifs with h₀ hY h₁ hY h₁
    · exact iff_of_true hr.2 (h₀.trans zero_le_one)
    · exact iff_of_true hr.2 h₀
    · exact iff_of_true ‹_› ‹_›
    · exact iff_of_false ‹_› ‹_›
    · exact iff_of_false (by rw [entropy_of_top_partition_zero]; exact hr.1.not_ge) ‹_›
    · exact iff_of_false (by rw [entropy_of_top_partition_zero]; exact hr.1.not_ge) ‹_›

theorem move_preserves_step_function_integral {g : Equiv.Perm (coordinate_function_space N)} (hg : Renaming g I) : (x.move g).step_three I = x.step_three I := by
  funext r
  simp only [path_2.step_three, move_restriction_commute hg, (hg.move_preserves_measure (adapted_2 x I _)).2]

end step_finite_decomposition

theorem integral_zero_of_zero_function (x : path_2 N) : step_repr_inner_product_formula I x zero_2 = 0 := by
  rw [step_repr_inner_product_formula, integral_congr_on_Ioc (v := fun _ => 0) fun r hr => by rw [step_function_constant_below_threshold constant_restriction_formula hr, mul_zero],
    intervalIntegral.integral_zero]

theorem integral_monotone_map (h : Y.is_pull_family I) (le : Y ≤ Y') : step_repr_inner_product_formula I (F Y) (F Y') = transition_coefficient_transition_coefficients I Y' := by
  have h' : Y'.is_pull_family I := h.trans le
  have val : ∀ r ∈ Ioc 0 (transition_coefficient_transition_coefficients I (submodule_family_from_aux I)), (F Y).step_three I r * (F Y').step_three I r =
      indicator {r | r ≤ transition_coefficient_transition_coefficients I Y'} (fun _ => (1 : ℝ)) r := fun r hr => by
    rw [indicator_function_step_function_integral h hr, indicator_function_step_function_integral h' hr, indicator_apply]
    by_cases hr' : r ≤ transition_coefficient_transition_coefficients I Y'
    · simp [hr', hr'.trans (entropy_antitone_in_partition I le)]
    · simp [hr']
  rw [step_repr_inner_product_formula, integral_congr_on_Ioc val, intervalIntegral.integral_indicator ⟨nonneg_ultrafilter_limit_functionals_2 _ _, entropy_antitone_in_partition I h'⟩]
  simp

theorem distribution_additive_on_disjoint_union (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') (t : ℝ) :
    invariant_extends_to_all_levels (I ∪ I') (x.add x') t = invariant_extends_to_all_levels I x t + invariant_extends_to_all_levels I' x' t := by
  rw [invariant_extends_to_all_levels, add_restriction_distributes h h' hd, entropy_additive_disjoint hd (adapted_2 _ _ _) (adapted_2 _ _ _), invariant_extends_to_all_levels, invariant_extends_to_all_levels]

theorem integral_additive_on_disjoint_union (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    step_repr_inner_product_formula (I ∪ I') (x.add x') (x.add x') = step_repr_inner_product_formula I x x + step_repr_inner_product_formula I' x' x' :=
  (thresholded_supremum_function h).inner_product_additive_sum_decomposition (thresholded_supremum_function h') (thresholded_supremum_function (h.add h' hd)) (distribution_additive_on_disjoint_union h h' hd)

theorem value_inequality_on_disjoint_decomposition (h : x.is_valid_path I) (h' : x'.is_valid_path I) (hd : Disjoint I D) (hc : comparable_admissible_path_inner_product (I ∪ D) x x')
    (hD : transition_coefficient_transition_coefficients D (submodule_family_from_aux D) ≠ 0) {s t : ℝ} (hs : s ≤ 0) (ht : ¬t ≤ 0) : x.mv_to_adjoin I s ≤ x'.mv_to_adjoin I t := by
  have comp := hc.2.2 s t
  rw [restrict_union_decompose h hd, restrict_union_decompose h' hd, constant_restriction_formula, constant_restriction_formula, ite_eq_left hs, ite_eq_right ht, inf_top_eq] at comp
  rcases comp with le | le
  · exact cancellation_with_disjoint_complement (adapted_2 _ _ _) (adapted_2 _ _ _) hd le
  · have top : ⊤ ≤ submodule_family_from_aux D := cancellation_with_disjoint_complement le_top le_rfl hd.symm
      (inf_le_right.trans ((adapted_2 x' I t).trans (le.trans inf_le_right)))
    exact absurd (by rw [top_le_iff.1 top, entropy_of_top_partition_zero]) hD

theorem coupling_symmetric (h : comparable_admissible_path_inner_product I x x') : comparable_admissible_path_inner_product I x' x := ⟨h.2.1, h.1, fun s t => (h.2.2 t s).symm⟩

theorem integral_invariant_under_disjoint_extension (h : x.is_valid_path I) (h' : x'.is_valid_path I) (hd : Disjoint I D) (hc : comparable_admissible_path_inner_product (I ∪ D) x x') :
    step_repr_inner_product_formula (I ∪ D) x x' = step_repr_inner_product_formula I x x' := by
  have h_zero_path_valid : (zero_2 : path_2 N).is_valid_path D := is_mono
  have more : ∀ {y : path_2 N}, y.is_valid_path I → ∀ t, invariant_extends_to_all_levels (I ∪ D) y t = invariant_extends_to_all_levels I y t + invariant_extends_to_all_levels D zero_2 t := fun hy t => by
    rw [← distribution_additive_on_disjoint_union hy h_zero_path_valid hd, add_zero_right]
  have drop : ∀ t, invariant_extends_to_all_levels D (zero_2 : path_2 N) t = if t ≤ 0 then transition_coefficient_transition_coefficients D (submodule_family_from_aux D) else 0 := fun t => by
    rw [invariant_extends_to_all_levels, constant_restriction_formula, apply_ite (transition_coefficient_transition_coefficients D), entropy_of_top_partition_zero]
  rw [← add_zero (step_repr_inner_product_formula I x x'), ← integral_zero_of_zero_function (I := D) zero_2]
  refine (step_function_properties_step_function_integral.inner_product_additive_min_decomposition (thresholded_supremum_function h) (thresholded_supremum_function h') (thresholded_supremum_function h_zero_path_valid) (thresholded_supremum_function h_zero_path_valid) (thresholded_supremum_function hc.1)
    (thresholded_supremum_function hc.2.1) fun s t => ?_ :)
  have pos := nonneg_ultrafilter_limit_functionals_2 D (submodule_family_from_aux D)
  rw [more h, more h', drop, drop]
  by_cases hD : transition_coefficient_transition_coefficients D (submodule_family_from_aux D) = 0
  · simp [hD]
  split_ifs with hs ht ht
  · rw [min_self, min_add_add_right]
  · have le : invariant_extends_to_all_levels I x' t ≤ invariant_extends_to_all_levels I x s := entropy_antitone_in_partition I (value_inequality_on_disjoint_decomposition h h' hd hc hD hs ht)
    rw [min_eq_right le, min_eq_right pos, min_eq_right (add_le_add le pos)]
  · have le : invariant_extends_to_all_levels I x s ≤ invariant_extends_to_all_levels I x' t := entropy_antitone_in_partition I (value_inequality_on_disjoint_decomposition h' h hd (coupling_symmetric hc) hD ht hs)
    rw [min_eq_left le, min_eq_left pos, min_eq_left (add_le_add le pos)]
  · rw [min_self, min_add_add_right]

theorem integral_invariant_under_domain_extension (h : x.is_valid_path I) (h' : x'.is_valid_path I) (le : I ⊆ I') (hc : comparable_admissible_path_inner_product I' x x') :
    step_repr_inner_product_formula I' x x' = step_repr_inner_product_formula I x x' := by
  rw [← Finset.union_sdiff_of_subset le] at hc ⊢
  exact integral_invariant_under_disjoint_extension h h' Finset.disjoint_sdiff hc

theorem coupling_reflexive (h : x.is_valid_path I) : comparable_admissible_path_inner_product I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => restriction_monotone_step_function_integral h st) fun s_component => restriction_monotone_step_function_integral h s_component⟩

theorem integral_zero_implies_zero_element (h : x.is_valid_path I) (h₀ : step_repr_inner_product_formula I x x = 0) : x = zero_2 := by
  obtain ⟨above, below⟩ := (thresholded_supremum_function h).zero_inner_product_self_implies_step_function h₀
  funext t
  rw [nonzero_eval_subtype.step_function_index_renaming_agreement]
  split_ifs with ht
  · rw [h.neg t ht, ← entropy_strict_antitone (Y := submodule_family_from_aux I) le_rfl (adapted_2 x I t) (below t ht).ge, agreement_relations_complementary]
  · rw [← restriction_eq_on_I h (not_le.1 ht)]
    exact entropy_strict_antitone (adapted_2 x I t) le_top ((above t (not_le.1 ht)).trans (entropy_of_top_partition_zero I).symm).le

end entropy_decomposition_determinant.step_function_integral
