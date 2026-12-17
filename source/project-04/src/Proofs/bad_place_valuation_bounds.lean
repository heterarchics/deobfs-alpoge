import Proofs.dixon_abc_height_bounds

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.heights_valuations_kahler

open NumberField Height Module Polynomial
open adelic_structure
open bounded_height_framework.height_bound_conjectures_2.adelic_structure

namespace bad_place_pairwise_valuation

variable {E : Type} [Field E] [NumberField E] {d : ℕ} {α : Fin d → E}

def bad_place_set (α : Fin d → E) : Set (FinitePlace E) :=
  ⋃ p : Fin d × Fin d, {w | p.1 ≠ p.2 ∧ w (α p.1 - α p.2) ≠ 1}

lemma bad_place_set_finite (hα : Function.Injective α) : (bad_place_set α).Finite := by
  refine Set.finite_iUnion fun p => ?_
  by_cases h : p.1 = p.2
  · simp [h]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hα.ne h))) ?_
    intro w hw
    exact Function.mem_mulSupport.mpr hw.2

lemma good_place_diff_eq_one {w : FinitePlace E} (hw : w ∉ bad_place_set α) {a b : Fin d} (hab : a ≠ b) :
    w (α a - α b) = 1 := by
  by_contra h
  exact hw (Set.mem_iUnion.mpr ⟨(a, b), hab, h⟩)

lemma good_place_diff_le_one {w : FinitePlace E} (hw : w ∉ bad_place_set α) (a b : Fin d) :
    w (α a - α b) ≤ 1 := by
  by_cases h : a = b
  · simp [h]
  · exact (good_place_diff_eq_one hw h).le

def sigma_tendsto_at_top (α : Fin d → E) (w : FinitePlace E) : ℝ := ⨆ p : Fin d × Fin d, w (α p.1 - α p.2)

def lower_step_map (α : Fin d → E) (w : FinitePlace E) (i : Fin d) : ℝ :=
  ⨆ p : {j // j ≠ i} × {j // j ≠ i}, w (α p.1.1 - α p.2.1)

lemma geodesic_point_bound (hd : 3 ≤ d) (i : Fin d) :
    ∃ j k : Fin d, j ≠ k ∧ j ≠ i ∧ k ≠ i := by
  have : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp this
  exact ⟨j, k, hjk, Finset.ne_of_mem_erase hj, Finset.ne_of_mem_erase hk⟩

lemma pairwise_le_max_valuation (α : Fin d → E) (w : FinitePlace E) (a b : Fin d) : w (α a - α b) ≤ sigma_tendsto_at_top α w :=
  le_ciSup (f := fun p : Fin d × Fin d => w (α p.1 - α p.2)) (Finite.bddAbove_range _) (a, b)

lemma pairwise_le_excluding_max (α : Fin d → E) (w : FinitePlace E) {i j k : Fin d} (hj : j ≠ i) (hk : k ≠ i) :
    w (α j - α k) ≤ lower_step_map α w i :=
  le_ciSup (f := fun p : {j // j ≠ i} × {j // j ≠ i} => w (α p.1.1 - α p.2.1))
    (Finite.bddAbove_range _) (⟨j, hj⟩, ⟨k, hk⟩)

lemma excluding_max_le_global_max (hd : 3 ≤ d) (w : FinitePlace E) (i : Fin d) : lower_step_map α w i ≤ sigma_tendsto_at_top α w := by
  obtain ⟨j, k, -, hj, hk⟩ := geodesic_point_bound hd i
  have : Nonempty ({j // j ≠ i} × {j // j ≠ i}) := ⟨(⟨j, hj⟩, ⟨k, hk⟩)⟩
  exact ciSup_le fun p => pairwise_le_max_valuation α w _ _

lemma excluding_max_positive (hd : 3 ≤ d) (hα : Function.Injective α) (w : FinitePlace E) (i : Fin d) :
    0 < lower_step_map α w i := by
  obtain ⟨j, k, hjk, hj, hk⟩ := geodesic_point_bound hd i
  exact (FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (hα.ne hjk))).trans_le (pairwise_le_excluding_max α w hj hk)

lemma global_max_positive (hd : 3 ≤ d) (hα : Function.Injective α) (w : FinitePlace E) : 0 < sigma_tendsto_at_top α w :=
  (excluding_max_positive hd hα w ⟨0, by omega⟩).trans_le (excluding_max_le_global_max hd w _)

lemma exists_min_excluding_max (hd : 3 ≤ d) (α : Fin d → E) (w : FinitePlace E) :
    ∃ i, ⨅ j, lower_step_map α w j = lower_step_map α w i := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (lower_step_map α w) Finset.univ_nonempty
  exact ⟨i, le_antisymm (ciInf_le (Finite.bddBelow_range _) i)
    (le_ciInf fun j => hi j (Finset.mem_univ _))⟩

lemma exists_ratio_eq_global_max (hd : 3 ≤ d) (α : Fin d → E) (w : FinitePlace E) :
    ∃ i, cross_ratio_quotient_height_bound_conjectures_3 α w = sigma_tendsto_at_top α w / lower_step_map α w i := by
  obtain ⟨i, hi⟩ := exists_min_excluding_max hd α w
  exact ⟨i, by rw [cross_ratio_quotient_height_bound_conjectures_3, ← hi]; rfl⟩

lemma local_factor_lower_bound (hd : 3 ≤ d) (hα : Function.Injective α) (w : FinitePlace E) :
    1 ≤ cross_ratio_quotient_height_bound_conjectures_3 α w := by
  obtain ⟨i, hi⟩ := exists_ratio_eq_global_max hd α w
  rw [hi]
  exact (one_le_div (excluding_max_positive hd hα w i)).mpr (excluding_max_le_global_max hd w i)

lemma local_factor_eq_one_outside_bad_set (hd : 3 ≤ d) {w : FinitePlace E} (hw : w ∉ bad_place_set α) : sigma_tendsto_at_top α w = 1 := by
  have height_zero_one_bound : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have : Nonempty (Fin d × Fin d) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine le_antisymm (ciSup_le fun p => good_place_diff_le_one hw _ _) ?_
  exact (good_place_diff_eq_one hw height_zero_one_bound).symm.le.trans (pairwise_le_max_valuation α w _ _)

lemma coordinate_local_factor_eq_one_outside_bad_set (hd : 3 ≤ d) {w : FinitePlace E} (hw : w ∉ bad_place_set α) (i : Fin d) :
    lower_step_map α w i = 1 := by
  obtain ⟨j, k, hjk, hj, hk⟩ := geodesic_point_bound hd i
  have : Nonempty ({j // j ≠ i} × {j // j ≠ i}) := ⟨(⟨j, hj⟩, ⟨k, hk⟩)⟩
  refine le_antisymm (ciSup_le fun p => good_place_diff_le_one hw _ _) ?_
  exact (good_place_diff_eq_one hw hjk).symm.le.trans (pairwise_le_excluding_max α w hj hk)

lemma local_factor_eq_one_outside_bad_set_full (hd : 3 ≤ d) {w : FinitePlace E} (hw : w ∉ bad_place_set α) :
    cross_ratio_quotient_height_bound_conjectures_3 α w = 1 := by
  obtain ⟨i, hi⟩ := exists_ratio_eq_global_max hd α w
  rw [hi, local_factor_eq_one_outside_bad_set hd hw, coordinate_local_factor_eq_one_outside_bad_set hd hw, div_one]

lemma sum_log_ratio_upper_bound (hd : 3 ≤ d) (hα : Function.Injective α) {a b : Fin d} (hab : a ≠ b) :
    ∑ᶠ w : FinitePlace E, Real.log (sigma_tendsto_at_top α w / w (α a - α b)) ≤ pairwise_difference_log_height α := by
  have hy0 : α a - α b ≠ 0 := sub_ne_zero.mpr (hα.ne hab)
  have hx : (fun p : Fin d × Fin d => α p.1 - α p.2) ≠ 0 := fun h => hy0 (congrFun h (a, b))
  have hwy : ∀ w : FinitePlace E, 0 < w (α a - α b) := fun w => FinitePlace.pos_iff.mpr hy0
  have hq : ∀ w : FinitePlace E, 0 < sigma_tendsto_at_top α w / w (α a - α b) :=
    fun w => div_pos (global_max_positive hd hα w) (hwy w)
  have hpos : 0 < ∏ᶠ w : FinitePlace E, sigma_tendsto_at_top α w / w (α a - α b) :=
    finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) hq
  have hM : (fun w : FinitePlace E => sigma_tendsto_at_top α w).HasFiniteMulSupport := by
    refine Set.Finite.subset (bad_place_set_finite hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_mulSupport.mp hw) (local_factor_eq_one_outside_bad_set hd h)
  have hY : (fun w : FinitePlace E => w (α a - α b)).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hy0
  rw [← Real.log_finprod hq, pairwise_difference_log_height, Height.logHeight_eq_log_mulHeight]
  refine Real.log_le_log hpos ?_
  rw [finprod_div_distrib hM hY, NumberField.mulHeight_eq hx]
  have hpf := NumberField.prod_abs_eq_one hy0
  have hB' : 0 ≤ ∏ᶠ w : FinitePlace E, w (α a - α b) := finprod_nonneg fun w => (hwy w).le
  have b_nonneg : (∏ᶠ w : FinitePlace E, w (α a - α b)) ≠ 0 := by
    intro h; rw [h, mul_zero] at hpf; exact zero_ne_one hpf
  have hB : 0 ≤ ∏ᶠ w : FinitePlace E, sigma_tendsto_at_top α w :=
    finprod_nonneg fun w => (global_max_positive hd hα w).le
  have hA : (∏ v : InfinitePlace E, v (α a - α b) ^ v.mult) ≤
      ∏ v : InfinitePlace E, (⨆ p : Fin d × Fin d, v (α p.1 - α p.2)) ^ v.mult :=
    Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg _ _) _) fun v _ =>
      pow_le_pow_left₀ (apply_nonneg _ _)
        (le_ciSup (f := fun p : Fin d × Fin d => v (α p.1 - α p.2)) (Finite.bddAbove_range _)
          (a, b)) _
  calc (∏ᶠ w : FinitePlace E, sigma_tendsto_at_top α w) / ∏ᶠ w : FinitePlace E, w (α a - α b)
      = (∏ v : InfinitePlace E, v (α a - α b) ^ v.mult) *
          ∏ᶠ w : FinitePlace E, sigma_tendsto_at_top α w := by
        rw [div_eq_iff b_nonneg]
        linear_combination (-(∏ᶠ w : FinitePlace E, sigma_tendsto_at_top α w)) * hpf
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hB

lemma rank_bound_induction (hd : 3 ≤ d) (hα : Function.Injective α) :
    (d - 2 : ℝ) * local_contribution α ≤ d * pairwise_difference_log_height α := by
  classical
  set S : Finset (Fin d × Fin d) := (Finset.univ : Finset (Fin d)).offDiag with hS
  set g : FinitePlace E → Fin d × Fin d → ℝ :=
    fun w p => Real.log (sigma_tendsto_at_top α w / w (α p.1 - α p.2)) with hg
  have hg0 : ∀ w, w ∉ bad_place_set α → ∀ p, g w p = 0 := by
    intro w hw p
    simp only [hg, local_factor_eq_one_outside_bad_set hd hw]
    by_cases h : p.1 = p.2
    · simp [h]
    · simp [good_place_diff_eq_one hw h]
  have hgs : ∀ p ∈ S, (fun w => g w p).HasFiniteSupport := by
    intro p _
    refine Set.Finite.subset (bad_place_set_finite hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_support.mp hw) (hg0 w h p)
  have h1 : ∑ p ∈ S, ∑ᶠ w, g w p ≤ ∑ p ∈ S, pairwise_difference_log_height α :=
    Finset.sum_le_sum fun p hp => sum_log_ratio_upper_bound hd hα (Finset.mem_offDiag.mp hp).2.2
  rw [← finsum_sum_comm S (fun w p => g w p) hgs, Finset.sum_const, nsmul_eq_mul] at h1
  have h_encard_le_card : (S.card : ℝ) = d * ((d : ℝ) - 1) := by
    rw [hS, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring
  have h2 : ∀ w, ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.log (cross_ratio_quotient_height_bound_conjectures_3 α w) ≤
      ∑ p ∈ S, g w p := by
    intro w
    obtain ⟨i, hi⟩ := exists_ratio_eq_global_max hd α w
    set T : Finset (Fin d × Fin d) := (Finset.univ.erase i).offDiag with hT
    have hTS : T ⊆ S := Finset.offDiag_mono (Finset.erase_subset _ _)
    have hc : (Finset.univ.erase i).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hTcard : (T.card : ℝ) = ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
      rw [hT, Finset.offDiag_card, hc, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast
      ring
    have hle : ∀ p ∈ T, Real.log (cross_ratio_quotient_height_bound_conjectures_3 α w) ≤ g w p := by
      intro p hp
      obtain ⟨hp1, hp2, ne_proof⟩ := Finset.mem_offDiag.mp hp
      have hy := FinitePlace.pos_iff (w := w).mpr (sub_ne_zero.mpr (hα.ne ne_proof))
      rw [hi]
      refine Real.log_le_log (div_pos (global_max_positive hd hα w) (excluding_max_positive hd hα w i)) ?_
      exact div_le_div_of_nonneg_left (global_max_positive hd hα w).le hy
        (pairwise_le_excluding_max α w (Finset.ne_of_mem_erase hp1) (Finset.ne_of_mem_erase hp2))
    have hnn : ∀ p ∈ S, p ∉ T → 0 ≤ g w p := by
      intro p hp _
      have hy := FinitePlace.pos_iff (w := w).mpr
        (sub_ne_zero.mpr (hα.ne (Finset.mem_offDiag.mp hp).2.2))
      exact Real.log_nonneg ((one_le_div hy).mpr (pairwise_le_max_valuation α w _ _))
    calc ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.log (cross_ratio_quotient_height_bound_conjectures_3 α w)
        = T.card • Real.log (cross_ratio_quotient_height_bound_conjectures_3 α w) := by rw [nsmul_eq_mul, hTcard]
      _ ≤ ∑ p ∈ T, g w p := Finset.card_nsmul_le_sum T _ _ hle
      _ ≤ ∑ p ∈ S, g w p := Finset.sum_le_sum_of_subset_of_nonneg hTS hnn
  have hL : (fun w => ((d : ℝ) - 1) * ((d : ℝ) - 2) *
      Real.log (cross_ratio_quotient_height_bound_conjectures_3 α w)).HasFiniteSupport := by
    refine Set.Finite.subset (bad_place_set_finite hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_support.mp hw) (by rw [local_factor_eq_one_outside_bad_set_full hd h, Real.log_one, mul_zero])
  have hR : (fun w => ∑ p ∈ S, g w p).HasFiniteSupport := by
    refine Set.Finite.subset (bad_place_set_finite hα) fun w hw => ?_
    by_contra h
    exact (Function.mem_support.mp hw) (Finset.sum_eq_zero fun p _ => hg0 w h p)
  have h3 := finsum_le_finsum hL hR h2
  rw [← mul_finsum] at h3
  have moller_column_decomposition : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h4 : ((d : ℝ) - 1) * ((d - 2 : ℝ) * local_contribution α) ≤
      ((d : ℝ) - 1) * (d * pairwise_difference_log_height α) := by
    have := h3.trans h1
    rw [h_encard_le_card] at this
    unfold local_contribution
    linarith
  exact le_of_mul_le_mul_left h4 moller_column_decomposition

end bad_place_pairwise_valuation

theorem bad_place_pairwise_valuation : dixon_lower_bound_dixon_abc_height_bounds_3 := by
  intro E _ _ d α hd hα
  refine ⟨fun v => bad_place_pairwise_valuation.local_factor_lower_bound hd hα v,
    Set.Finite.subset (bad_place_pairwise_valuation.bad_place_set_finite hα) fun w hw => ?_,
    bad_place_pairwise_valuation.rank_bound_induction hd hα⟩
  by_contra h
  exact hw (bad_place_pairwise_valuation.local_factor_eq_one_outside_bad_set_full hd h)

end bounded_height_framework.height_bound_conjectures_2.heights_valuations_kahler
