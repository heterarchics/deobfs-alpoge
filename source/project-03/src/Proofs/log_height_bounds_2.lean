module
public import Proofs.discriminant_height_bound_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height Real Module

namespace log_height_nat_bounds

theorem log_height_natural_number_bound (F : Type) [Field F] [NumberField F] (m : ℕ) :
    logHeight₁ (m : F) ≤ finrank ℚ F * log m := by
  have h := logHeight₁_sum_le (K := F) (Finset.range m) (fun _ => (1 : F))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, logHeight₁_one,
    smul_zero, add_zero, totalWeight_eq_finrank] at h
  exact h

theorem log_height_linear_combination_bound_log_height_nat_bounds (F : Type) [Field F] [NumberField F] (T : Finset F) (c : F → ℕ)
    (J : ℝ) (left_kernel_of_one_minus_eps : 1 ≤ J) (hT : ∀ t ∈ T, logHeight₁ t ≤ J) (hc : ∀ t, c t ≤ finrank ℚ F ^ 2)
    (hcard : T.card ≤ finrank ℚ F) :
    logHeight₁ (∑ t ∈ T, (c t : F) * t) ≤
      ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
  have moller_character_formula : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := zero_le_one.trans left_kernel_of_one_minus_eps
  have h_card_bound_30 : (T.card : ℝ) ≤ finrank ℚ F := by exact_mod_cast hcard
  have log_height_bound_2 : ∀ t ∈ T, logHeight₁ ((c t : F) * t) ≤ (finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J := by
    intro t ht
    have hct : (c t : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := by exact_mod_cast hc t
    calc logHeight₁ ((c t : F) * t) ≤ logHeight₁ (c t : F) + logHeight₁ t := logHeight₁_mul_le _ _
      _ ≤ finrank ℚ F * log (c t) + J := add_le_add (log_height_natural_number_bound F _) (hT t ht)
      _ ≤ finrank ℚ F * (c t : ℝ) + J := by
        gcongr
        exact log_le_self (Nat.cast_nonneg _)
      _ ≤ (finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J := by gcongr
  have hsum := logHeight₁_sum_le (K := F) T (fun t => (c t : F) * t)
  rw [totalWeight_eq_finrank] at hsum
  have nonvanishing_log_representation : log (T.card : ℝ) ≤ finrank ℚ F := (log_le_self (Nat.cast_nonneg _)).trans h_card_bound_30
  have h_sum_eq_4 : ∑ t ∈ T, logHeight₁ ((c t : F) * t) ≤
      (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J) := by
    calc ∑ t ∈ T, logHeight₁ ((c t : F) * t)
        ≤ ∑ t ∈ T, ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J) := Finset.sum_le_sum log_height_bound_2
      _ = T.card * ((finrank ℚ F : ℝ) * (finrank ℚ F : ℝ) ^ 2 + J) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hmul : (finrank ℚ F : ℝ) * log (T.card : ℝ) ≤ (finrank ℚ F : ℝ) * finrank ℚ F :=
    mul_le_mul_of_nonneg_left nonvanishing_log_representation moller_character_formula
  have v_le_bound_expr : 0 ≤ ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4) * (J - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.2 left_kernel_of_one_minus_eps)
  nlinarith

theorem log_height_nat_mul_element_bound (F : Type) [Field F] [NumberField F] (θ : F) (n : ℕ) (hn : n ≠ 0)
    (hle : (n : ℝ) ≤ mulHeight₁ θ) :
    logHeight₁ ((n : F) * θ) ≤ ((finrank ℚ F : ℝ) + 1) * logHeight₁ θ := by
  have nonvanishing_log_representation : log (n : ℝ) ≤ logHeight₁ θ :=
    log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn) hle
  calc logHeight₁ ((n : F) * θ) ≤ logHeight₁ (n : F) + logHeight₁ θ := logHeight₁_mul_le _ _
    _ ≤ finrank ℚ F * log n + logHeight₁ θ := by gcongr; exact log_height_natural_number_bound F n
    _ ≤ finrank ℚ F * logHeight₁ θ + logHeight₁ θ := by gcongr
    _ = ((finrank ℚ F : ℝ) + 1) * logHeight₁ θ := by ring

theorem adjoin_preserved_by_nat_mul (F : Type) [Field F] [NumberField F] (θ : F) (n : ℕ) (hn : n ≠ 0)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : IntermediateField.adjoin ℚ {(n : F) * θ} = ⊤ := by
  rw [eq_top_iff, ← hθ, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
  have hn' : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hmem := IntermediateField.mem_adjoin_simple_self ℚ ((n : F) * θ)
  have hinv : ((n : F))⁻¹ ∈ IntermediateField.adjoin ℚ {(n : F) * θ} :=
    inv_mem (natCast_mem _ n)
  simpa [hn'] using mul_mem hinv hmem

end log_height_nat_bounds

open log_height_nat_bounds in
theorem discriminant_bound_chain_theorem : log_height_nat_bounds := by
  intro hFG h_transpose_commute hDL h_divisor d
  refine ⟨2 * ((d : ℝ) - 1) * ((d : ℝ) + 1) * ((d : ℝ) ^ 2 + (d : ℝ) ^ 4 + d) + (d : ℝ) ^ 2 * log 2, ?_⟩
  intro F _ _ hd S J left_kernel_of_one_minus_eps hS hgen
  obtain ⟨T, hTS, hTcard, h_span_witness⟩ := hFG F S hgen
  obtain ⟨c, hc, theta_property⟩ := h_transpose_commute F T h_span_witness
  obtain ⟨n, hn, hnle, h_is_integral_16⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := log_height_linear_combination_bound_log_height_nat_bounds F T c J left_kernel_of_one_minus_eps (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := log_height_nat_mul_element_bound F _ n hn hnle
  have h1 := hDL F _ h_is_integral_16 (adjoin_preserved_by_nat_mul F _ n hn theta_property)
  have h2 := h_divisor F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have nonvanishing_log_representation := (log_le_log hdisc h1).trans h2
  subst hd
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := zero_le_one.trans left_kernel_of_one_minus_eps
  have hpos := zero_le_logHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * log 2 * J :=
    le_mul_of_one_le_right (by positivity) left_kernel_of_one_minus_eps
  nlinarith

end bounded_height_framework.height_conjectures_and_cross_ratio
