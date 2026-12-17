module
public import Proofs.product_entropy_bounds
public import Proofs.entropy_mutual_info_bounds
public import Proofs.product_measure_min_bound
public import Proofs.measurable_selection_bound

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real
open scoped Classical

private theorem entropy_bound_inequality (p κ S : ℝ) (hpk : p ≤ κ) (hκ : 0 < κ) (h_kappa_le_quarter : κ ≤ 1 / 4)
    (hS : 0 ≤ S) :
    (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) + Real.sqrt p * (S / 2) ≤
      κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * S := by
  have h_kappa_ge_one : 0 < 1 - κ := by linarith
  have hd : Real.log κ ≤ Real.log (1 - κ) := Real.log_le_log hκ (by linarith)
  have h_log_two_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hb : 1 - (1 - κ)⁻¹ ≤ Real.log (1 - κ) := Real.one_sub_inv_le_log_of_pos h_kappa_ge_one
  have he : (1 - κ) * (1 - (1 - κ)⁻¹) = -κ := by field_simp; ring
  have hb' : -κ ≤ (1 - κ) * Real.log (1 - κ) := he ▸ mul_le_mul_of_nonneg_left hb h_kappa_ge_one.le
  have hsq : Real.sqrt p * (S / 2) ≤ Real.sqrt κ * S := by
    have := Real.sqrt_le_sqrt hpk
    nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg κ]
  have h1 := mul_le_mul_of_nonneg_right hpk (sub_nonneg.mpr hd)
  have h2 := mul_le_mul_of_nonneg_right hpk h_log_two_nonneg
  nlinarith

theorem entropy_axioms_implies_product_bound_alias : entropy_axioms_implies_explicit_product_bound := by
  intro h_closed_bound κ hκ h_kappa_le_quarter Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW h_indicator_eval
  have hμ : (μ₁.finset_prod_x μ₂).is_probability_measure_entropy_mutual_information_fundamentals := entropy_mutual_info_bounds.prod_measure_is_probability h₁ h₂
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have hp₁ : ∀ E, 0 ≤ μ₁.measure_of_event E := fun E => Finset.sum_nonneg fun ω _ => hw₁ ω
  have hp₂ : ∀ E, 0 ≤ μ₂.measure_of_event E := fun E => Finset.sum_nonneg fun ω _ => hw₂ ω
  obtain ⟨m, hm⟩ := measurable_selection.measurable_selection_bound (μ₁.finset_prod_x μ₂) hμ (fun ω => x ω.1) W
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : G → Ω₁ → ℝ, ∀ a ω, R₁ a ω =
      μ₁.measure_of_event (fun ω' => x ω' = a ∧ al ω' = al ω) / μ₁.measure_of_event (fun ω' => al ω' = al ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : G → Ω₂ → ℝ, ∀ v ω, R₂ v ω =
      μ₂.measure_of_event (fun ω' => y ω' = v ∧ be ω' = be ω) / μ₂.measure_of_event (fun ω' => be ω' = be ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : G → Ω₁ × Ω₂ → ℝ, ∀ a ω, Q a ω =
      if a = m (W ω) then 1 - κ else κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : Ω₁ → ℝ, ∀ ω, i ω = Real.log (μ₁.measure_of_event fun ω' => al ω' = al ω) -
      Real.log (μ₁.measure_of_event fun ω' => x ω' = x ω ∧ al ω' = al ω) := ⟨_, fun _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Ω₂ → ℝ, ∀ ω, j ω = Real.log (μ₂.measure_of_event fun ω' => be ω' = be ω) -
      Real.log (μ₂.measure_of_event fun ω' => y ω' = y ω ∧ be ω' = be ω) := ⟨_, fun _ => rfl⟩
  have h_r_nonneg_2 : ∀ a ω, 0 ≤ R₁ a ω := fun a ω => by rw [hR₁]; exact div_nonneg (hp₁ _) (hp₁ _)
  have h_r2_nonneg : ∀ v ω, 0 ≤ R₂ v ω := fun v ω => by rw [hR₂]; exact div_nonneg (hp₂ _) (hp₂ _)
  have hpos₁ : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 < μ₁.measure_of_event (fun ω' => x ω' = x ω ∧ al ω' = al ω) ∧
      μ₁.measure_of_event (fun ω' => x ω' = x ω ∧ al ω' = al ω) ≤ μ₁.measure_of_event (fun ω' => al ω' = al ω) := fun ω hω hw =>
    ⟨entropy_mutual_info_bounds.measure_positive_on_support μ₁ hw₁ hω hw ⟨rfl, rfl⟩, entropy_mutual_info_bounds.measure_monotone_event μ₁ hw₁ fun _ h => h.2⟩
  have hpos₂ : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 < μ₂.measure_of_event (fun ω' => y ω' = y ω ∧ be ω' = be ω) ∧
      μ₂.measure_of_event (fun ω' => y ω' = y ω ∧ be ω' = be ω) ≤ μ₂.measure_of_event (fun ω' => be ω' = be ω) := fun ω hω hw =>
    ⟨entropy_mutual_info_bounds.measure_positive_on_support μ₂ hw₂ hω hw ⟨rfl, rfl⟩, entropy_mutual_info_bounds.measure_monotone_event μ₂ hw₂ fun _ h => h.2⟩
  have h_weight_positive : ∀ ω ∈ (μ₁.finset_prod_x μ₂).supp, 0 < (μ₁.finset_prod_x μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hw
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hω
    have hw' : 0 < μ₁.w ω.1 * μ₂.w ω.2 := hw
    refine ⟨h1, h2, lt_of_le_of_ne (hw₁ _) fun h => ?_, lt_of_le_of_ne (hw₂ _) fun h => ?_⟩
    · rw [← h, zero_mul] at hw'; exact lt_irrefl _ hw'
    · rw [← h, mul_zero] at hw'; exact lt_irrefl _ hw'
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₁ ω hω hw
    rw [hi]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hj0 : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₂ ω hω hw
    rw [hj]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hG := entropy_mutual_info_bounds.conditional_mutual_info_bound_entropy_mutual_info_bounds (μ₁.finset_prod_x μ₂) (fun ω => x ω.1) W Q hμ ?hQ ?hnn ?hsum ?hpos
  case hQ =>
    intro ω hω ω' h_omega_ge_half term_zvchqr a
    have e := hW ω hω ω' h_omega_ge_half term_zvchqr
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, eval_rename_sum_inr_eq_aeval_map⟩ := e
    rw [hQ, hQ, hR₁, hR₁, hR₂, hR₂, term_zvchqr, e1, e2, eval_rename_sum_inr_eq_aeval_map]
  case hnn =>
    intro ω _ a
    rw [hQ]
    split_ifs
    · linarith
    · exact mul_nonneg hκ.le (div_nonneg (add_nonneg (h_r_nonneg_2 _ _) (h_r2_nonneg _ _)) two_pos.le)
  case hsum =>
    intro ω _
    set T := ((μ₁.finset_prod_x μ₂).supp.filter fun ω' => W ω' = W ω).image fun ω => x ω.1
    have hS₁ : ∑ a ∈ T, R₁ a ω.1 ≤ 1 := by
      simp only [hR₁, ← Finset.sum_div]
      exact div_le_one_of_le₀ (entropy_mutual_info_bounds.sum_measure_bound_by_card μ₁ hw₁ x T _) (hp₁ _)
    have hS₂ : ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2 ≤ 1 := by
      simp only [hR₂, ← Finset.sum_div]
      refine div_le_one_of_le₀ (le_trans (le_of_eq ?_) (entropy_mutual_info_bounds.sum_measure_bound_by_card μ₂ hw₂
        (fun ω' => x ω.1 + y ω.2 - y ω') T (fun ω' => be ω' = be ω.2))) (hp₂ _)
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold finitely_supported_weighted_measure.measure_of_event
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [h1]; abel, h2⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [← h1]; abel, h2⟩
    calc ∑ a ∈ T, Q a ω ≤ ∑ a ∈ T, ((if a = m (W ω) then 1 - κ else 0) +
          κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hQ]
          split_ifs
          · have := mul_nonneg hκ.le (div_nonneg (add_nonneg (h_r_nonneg_2 a ω.1)
              (h_r2_nonneg (x ω.1 + y ω.2 - a) ω.2)) two_pos.le)
            linarith
          · simp
      _ = (∑ a ∈ T, if a = m (W ω) then 1 - κ else 0) +
          κ * ((∑ a ∈ T, R₁ a ω.1 + ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 - κ) + κ * ((1 + 1) / 2) := by
          gcongr
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · linarith
      _ = 1 := by ring
  case hpos =>
    intro ω hω hw
    obtain ⟨m1, double_poly_map, period_matrix_col0, between_points_inequality⟩ := h_weight_positive ω hω hw
    rw [hQ]
    split_ifs
    · linarith
    · refine mul_pos hκ (div_pos (add_pos_of_pos_of_nonneg ?_ (h_r2_nonneg _ _)) two_pos)
      obtain ⟨h1, h2⟩ := hpos₁ ω.1 m1 period_matrix_col0
      rw [hR₁]; exact div_pos h1 (h1.trans_le h2)
  have existence_special_eigenvector : ∀ ω ∈ (μ₁.finset_prod_x μ₂).supp, (μ₁.finset_prod_x μ₂).w ω * -Real.log (Q (x ω.1) ω) ≤
      (μ₁.finset_prod_x μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h0 | hw
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    obtain ⟨m1, double_poly_map, period_matrix_col0, between_points_inequality⟩ := h_weight_positive ω hω hw
    rw [hQ]
    by_cases h_x_eq_m : x ω.1 = m (W ω)
    · simp only [h_x_eq_m, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
    simp only [h_x_eq_m, ne_eq, not_false_eq_true, ↓reduceIte, add_sub_cancel_left]
    obtain ⟨a1, a2⟩ := hpos₁ ω.1 m1 period_matrix_col0
    obtain ⟨exponential_size_bound, product_le_exponential⟩ := hpos₂ ω.2 double_poly_map between_points_inequality
    have hr1 : 0 < R₁ (x ω.1) ω.1 := by rw [hR₁]; exact div_pos a1 (a1.trans_le a2)
    have norm_inv_two_real_le_one : 0 < R₂ (y ω.2) ω.2 := by rw [hR₂]; exact div_pos exponential_size_bound (exponential_size_bound.trans_le product_le_exponential)
    have l1 : Real.log (R₁ (x ω.1) ω.1) = -i ω.1 := by
      rw [hR₁, Real.log_div a1.ne' (a1.trans_le a2).ne', hi]; ring
    have q_times_H1_times_exp_le_H1_pi : Real.log (R₂ (y ω.2) ω.2) = -j ω.2 := by
      rw [hR₂, Real.log_div exponential_size_bound.ne' (exponential_size_bound.trans_le product_le_exponential).ne', hj]; ring
    have hsum := add_pos hr1 norm_inv_two_real_le_one
    have nonvanishing_log_representation : Real.log (κ * ((R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) / 2)) =
        Real.log κ + Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) - Real.log 2 := by
      rw [Real.log_mul hκ.ne' (div_pos hsum two_pos).ne', Real.log_div hsum.ne' two_ne_zero]; ring
    have ceiling_quotient_formula := Real.log_le_log hr1 (le_add_of_nonneg_right norm_inv_two_real_le_one.le)
    have degree_formula_local_embedding_approximation := Real.log_le_log norm_inv_two_real_le_one (le_add_of_nonneg_left hr1.le)
    have : -Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) ≤ min (i ω.1) (j ω.2) :=
      le_min (by linarith) (by linarith)
    rw [nonvanishing_log_representation]; linarith
  set p := (μ₁.finset_prod_x μ₂).measure_of_event fun ω => x ω.1 ≠ m (W ω) with poly_map_exists
  have hsplit : ∑ ω ∈ (μ₁.finset_prod_x μ₂).supp, (μ₁.finset_prod_x μ₂).w ω *
      (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2) else -Real.log (1 - κ)) =
      (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        ∑ ω ∈ (μ₁.finset_prod_x μ₂).supp, (μ₁.finset_prod_x μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
    have hp : p = ∑ ω ∈ (μ₁.finset_prod_x μ₂).supp, if x ω.1 ≠ m (W ω) then (μ₁.finset_prod_x μ₂).w ω else 0 := by
      simp only [poly_map_exists, finitely_supported_weighted_measure.measure_of_event, Finset.sum_filter]
    have e : ∀ ω, (μ₁.finset_prod_x μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) = -Real.log (1 - κ) * (μ₁.finset_prod_x μ₂).w ω -
          -Real.log (1 - κ) * (if x ω.1 ≠ m (W ω) then (μ₁.finset_prod_x μ₂).w ω else 0) +
        (Real.log 2 - Real.log κ) * (if x ω.1 ≠ m (W ω) then (μ₁.finset_prod_x μ₂).w ω else 0) +
        (μ₁.finset_prod_x μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
      intro ω; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2, ← hp]
    ring
  have hCS := product_measure_min_bound_2.product_measure_min_bound μ₁ μ₂ h₁ h₂ i j kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 fun ω => x ω.1 ≠ m (W ω)
  have explicit_5x5_matrix : μ₁.expected_value i = μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al := by
    rw [entropy_mutual_info_bounds.conditional_mutual_info_formula, finitely_supported_weighted_measure.expected_value]; exact Finset.sum_congr rfl fun ω _ => by rw [hi]
  have h_e_s_in_j : μ₂.expected_value j = μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be := by
    rw [entropy_mutual_info_bounds.conditional_mutual_info_formula, finitely_supported_weighted_measure.expected_value]; exact Finset.sum_congr rfl fun ω _ => by rw [hj]
  rw [explicit_5x5_matrix, h_e_s_in_j, ← poly_map_exists] at hCS
  have hS : 0 ≤ μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be :=
    add_nonneg (h_closed_bound μ₁ x al al h₁).1 (h_closed_bound μ₂ y be be h₂).1
  calc (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => x ω.1) W
      ≤ ∑ ω ∈ (μ₁.finset_prod_x μ₂).supp, (μ₁.finset_prod_x μ₂).w ω * -Real.log (Q (x ω.1) ω) := hG
    _ ≤ _ := Finset.sum_le_sum existence_special_eigenvector
    _ = _ := hsplit
    _ ≤ (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        Real.sqrt p * ((μ₁.conditional_entropy_entropy_mutual_information_fundamentals x al + μ₂.conditional_entropy_entropy_mutual_information_fundamentals y be) / 2) := by
        gcongr
        convert hCS using 4
    _ ≤ _ := entropy_bound_inequality p κ _ (hm.trans h_indicator_eval) hκ h_kappa_le_quarter hS

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
