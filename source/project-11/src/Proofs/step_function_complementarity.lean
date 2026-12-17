module

public import Proofs.pi_submodule_lattice
public import Proofs.submodule_map_lattice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.step_idempotent_family_filtration
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {z z' : M.F} {R : ℕ}

theorem step_at_large_value_is_top (hz : is_step_function_matrix_step_filtration_foundations z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem step_above_bound_is_bot (hz : is_step_function_matrix_step_filtration_foundations z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)

theorem step_sup_equals_integer_step (hz : is_step_function_matrix_step_filtration_foundations z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have : -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem shifted_step_function_one_point_lattice_measure_convolution_5 (hz : is_step_function_matrix_step_filtration_foundations z R) (m : ℤ) : z.C_measure_equals {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have ceil : ⌈(m : ℝ) - 1 / 2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step : z.step (m - 1 / 2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m : ℝ) - 1 / 2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, step, sub_self]

variable (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z') (hz : is_step_function_matrix_step_filtration_foundations z R)
include h hz

theorem filtration_step_compl (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  step_sup_equals_integer_step hz a ▸ h.symm.neg_relation_step_sup_compl a

theorem z_prime_satisfies_step_condition : is_step_function_matrix_step_filtration_foundations z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := finite_strict_complete_distance.compl_measure_additivity (filtration_step_compl h hz a)
    have h₂ := finite_strict_complete_distance.compl_measure_additivity (filtration_step_compl h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (valued_lattice.val_antisymm (z'.anti (Int.le_ceil a)) (by rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]; linarith)).symm
  · have := filtration_step_compl h hz (-R : ℤ)
    rw [Int.ceil_intCast, step_above_bound_is_bot hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := filtration_step_compl h hz (R + 1 : ℤ)
    rw [Int.ceil_intCast, step_at_large_value_is_top hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this

theorem compl_step_integer (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := filtration_step_compl h hz (1 - m : ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

omit h hz in
structure step_idempotent_structure (z z' : M.F) (R : ℕ) (e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop where
  H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair z z'
  int : is_step_function_matrix_step_filtration_foundations z R
  idem : ∀ m, e m * e m = e m
  mapped_sub : ∀ m : ℤ, map_algEndo (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, map_algEndo (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem exists_step_idempotent_family : ∃ e, step_idempotent_structure z z' R e := by
  choose e idem mapped_sub ker using fun m => compl_submodules_from_idempotent (compl_step_integer h hz m)
  exact ⟨e, h, hz, idem, mapped_sub, ker⟩

omit h hz
def stab_sup_pi (e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (m : ℤ) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra := e m - e (m + 1)

namespace step_idempotent_structure
variable {e : ℤ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (c : step_idempotent_structure z z' R e)
include c

theorem one_minus_em_idempotent (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem ker_one_minus_em_shifted (m : ℤ) : map_algEndo (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem em_left_mul_em_right {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (sub_map_top_idempotent_le_iff (c.idem l)).1 (by rw [c.mapped_sub, c.mapped_sub]; exact z.anti (Int.cast_le.2 hl))

theorem em_right_mul_em_left {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have := (sub_map_top_idempotent_le_iff (f := 1 - e l) (c.one_minus_em_idempotent m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

theorem em_vanishes_above_R {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  sub_map_top_iff_eq_zero.1 ((c.mapped_sub m).trans (step_above_bound_is_bot c.int hm))

theorem em_equals_one_below_neg_R {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (sub_map_top_iff_eq_zero.1 ((c.ker m).trans (step_above_bound_is_bot (z_prime_satisfies_step_condition c.H_dominates_image c.int) (by omega))))).symm

theorem el_mul_step_diff_eq_step_diff {l m : ℤ} (hl : l ≤ m) : e l * stab_sup_pi e m = stab_sup_pi e m := by
  rw [stab_sup_pi, mul_sub, c.em_left_mul_em_right hl, c.em_left_mul_em_right (by omega)]

theorem el_mul_step_diff_eq_zero {l m : ℤ} (hl : m < l) : e l * stab_sup_pi e m = 0 := by
  rw [stab_sup_pi, mul_sub, c.em_right_mul_em_left hl.le, c.em_right_mul_em_left (by omega), sub_self]

theorem step_diff_mul_el_eq_step_diff {l m : ℤ} (hl : l ≤ m) : stab_sup_pi e m * e l = stab_sup_pi e m := by
  rw [stab_sup_pi, sub_mul, c.em_right_mul_em_left hl, c.em_right_mul_em_left (by omega)]

theorem orthogonal_idempotent_vanishing {l m : ℤ} (hl : m < l) : stab_sup_pi e m * e l = 0 := by
  rw [stab_sup_pi, sub_mul, c.em_left_mul_em_right hl.le, c.em_left_mul_em_right (by omega), sub_self]

theorem idempotent_idempotent (m : ℤ) : stab_sup_pi e m * stab_sup_pi e m = stab_sup_pi e m := by
  rw [stab_sup_pi.eq_1 e m, sub_mul, ← stab_sup_pi, c.el_mul_step_diff_eq_step_diff le_rfl, c.el_mul_step_diff_eq_zero (by omega), sub_zero]

theorem orthogonal_idempotent_symmetric {l m : ℤ} (hl : l ≠ m) : stab_sup_pi e l * stab_sup_pi e m = 0 := by
  rw [stab_sup_pi.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.el_mul_step_diff_eq_step_diff hl.le, c.el_mul_step_diff_eq_step_diff (by omega), sub_self]
  · rw [c.el_mul_step_diff_eq_zero hl, c.el_mul_step_diff_eq_zero (by omega), sub_self]

theorem idempotent_sum_equals_one : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, stab_sup_pi e m = 1 := by
  have telescoping_valuation_bound : ∀ n : ℤ, -(R : ℤ) - 1 ≤ n → ∑ m ∈ Finset.Icc (-(R : ℤ)) n, stab_sup_pi e m = 1 - e (n + 1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.em_equals_one_below_neg_R (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, stab_sup_pi]
      abel
  rw [telescoping_valuation_bound R (by omega), c.em_vanishes_above_R (by omega), sub_zero]

theorem step_decomposition_via_idempotent (m : ℤ) : map_algEndo (stab_sup_pi e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have eval_fixed_point_under_phi : e m * (1 - e (m + 1)) = stab_sup_pi e m := by rw [mul_sub, mul_one, c.em_left_mul_em_right (by omega), stab_sup_pi]
  rw [← c.mapped_sub, ← c.ker_one_minus_em_shifted, sub_map_top_idempotent_inf (c.idem m) (c.one_minus_em_idempotent _), eval_fixed_point_under_phi]
  rw [eval_fixed_point_under_phi, sub_mul, one_mul, c.em_right_mul_em_left (by omega), stab_sup_pi]

theorem support_bound_by_predicate {f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → stab_sup_pi e i * f = 0) :
    map_algEndo f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (map_algEndo (stab_sup_pi e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.idempotent_sum_equals_one, Finset.sum_mul]
  refine sub_map_finset_sum_le fun i _ => ?_
  by_cases hi : p i
  · exact (support_product_le_left _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, map_algEndo_zero]
    exact bot_le

theorem step_as_supremum_of_idempotents (m : ℤ) : z.step m = ⨆ i ≥ m, (map_algEndo (stab_sup_pi e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.mapped_sub]
    exact c.support_bound_by_predicate fun i hi => c.orthogonal_idempotent_vanishing (not_le.1 hi)
  · rw [c.step_decomposition_via_idempotent]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem step_prime_as_supremum_of_idempotents (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (map_algEndo (stab_sup_pi e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.ker_one_minus_em_shifted]
    exact c.support_bound_by_predicate fun i hi => by rw [mul_sub, mul_one, c.step_diff_mul_el_eq_step_diff (by omega), sub_self]
  · rw [c.step_decomposition_via_idempotent]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem pair_filtration_iff_elementwise_bound (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level z z' S ↔ ∀ m, S.map_algEndo (e m) ≤ S := by
  simp only [c.H_dominates_image.stab_iff_stabilizes_all_pi, submodule_decompose_by_idempotent (c.idem _), c.mapped_sub, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (shifted_step_function_one_point_lattice_measure_convolution_5 c.int m).1
    have sup_icIci_family := (shifted_step_function_one_point_lattice_measure_convolution_5 (z_prime_satisfies_step_condition c.H_dominates_image c.int) (1 - m)).2
    rwa [(shifted_step_function_one_point_lattice_measure_convolution_5 c.int m).2, show -((m : ℝ) - 1 / 2) = (1 - m : ℤ) - 1 / 2 by push_cast; ring, sup_icIci_family] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem stab_iff_stabilizes_all_pi (S : M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level z z' S ↔ ∀ m, S.map_algEndo (stab_sup_pi e m) ≤ S := by
  rw [c.pair_filtration_iff_elementwise_bound]
  refine ⟨fun hS m => (sub_map_sub_le _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.idempotent_sum_equals_one, Finset.mul_sum]
  refine sub_map_finset_sum_le fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.el_mul_step_diff_eq_step_diff hi]
    exact hS i
  · rw [c.el_mul_step_diff_eq_zero hi, map_algEndo_zero]
    exact bot_le
end step_idempotent_structure

end matrix_step_filtration_foundations.step_idempotent_family_filtration
end entropy_decomposition_determinant
