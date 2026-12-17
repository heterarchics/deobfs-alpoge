module

public import Proofs.unit_equation_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField Height Module

private lemma finite_order_of_power_equality {F : Type} [Field F] {x : F} (hx : x ≠ 0) {i j : ℕ}
    (hij : i < j) (h : x ^ i = x ^ j) : IsOfFinOrder x := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
  have hxi : x ^ i ≠ 0 := pow_ne_zero i hx
  have hmul : x ^ i * x ^ (j - i) = x ^ i * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hij.le, mul_one, h]
  exact mul_left_cancel₀ hxi hmul

private lemma log_height_power_bound_valuation_height_bounds_5_2 {F : Type} [Field F] [NumberField F] {x : F} {M : ℕ}
    (hx : (M + 1 : ℝ) * logHeight₁ x < 1) {k : ℕ} (hk : k ≤ M) : logHeight₁ (x ^ k) ≤ 1 := by
  rw [logHeight₁_pow]
  have h0 := zero_le_logHeight₁ x
  have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk
  nlinarith

private lemma finite_order_from_height_pigeonhole {F : Type} [Field F] [NumberField F]
    {M : ℕ} (hM : {t : F | logHeight₁ t ≤ 1}.encard ≤ M) {x : F} (hx0 : x ≠ 0)
    (hx : (M + 1 : ℝ) * logHeight₁ x < 1) : IsOfFinOrder x := by
  have hinj : ¬ Set.InjOn (fun k : ℕ => x ^ k) (Finset.range (M + 1) : Set ℕ) := by
    intro hinj
    have himage : (fun k : ℕ => x ^ k) '' (Finset.range (M + 1) : Set ℕ) ⊆
        {t : F | logHeight₁ t ≤ 1} := by
      rintro _ ⟨k, hk, rfl⟩
      exact log_height_power_bound_valuation_height_bounds_5_2 hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hcard := (Set.encard_le_encard himage).trans hM
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range] at hcard
    have hle : M + 1 ≤ M := by exact_mod_cast hcard
    omega
  simp only [Set.InjOn, not_forall] at hinj
  obtain ⟨i, -, j, -, hij, kernel_nonzero⟩ := hinj
  rcases lt_or_gt_of_ne kernel_nonzero with h | h
  · exact finite_order_of_power_equality hx0 h hij
  · exact finite_order_of_power_equality hx0 h hij.symm

theorem instance_torsion_result : prop_of_valuation_height_bounds_5_2 := by
  intro B hB d F _ _ hF x hx0 hfin
  set M : ℕ := ∑ e ∈ Finset.range (d + 1), B e 1 with matrix_def_proof
  have hconst : (bound_d_plus_one_times_sum B d : ℝ) = ((d : ℝ) + 1) * ((M : ℝ) + 1) := by
    simp only [bound_d_plus_one_times_sum, matrix_def_proof]
    push_cast
    ring
  rw [hconst]
  by_contra hlt
  rw [not_le] at hlt
  apply hfin
  have b_mul_m_eq_one : B (finrank ℚ F) 1 ≤ M :=
    Finset.single_le_sum (f := fun e => B e 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hF))
  have h_factorization_7 : {t : F | logHeight₁ t ≤ 1}.encard ≤ B (finrank ℚ F) 1 := by
    have h := hB (finrank ℚ F) 1 F rfl
    simpa only [Nat.cast_one] using h
  have hM : {t : F | logHeight₁ t ≤ 1}.encard ≤ M :=
    h_factorization_7.trans (by exact_mod_cast b_mul_m_eq_one)
  refine finite_order_from_height_pigeonhole hM hx0 ?_
  have hn : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnd : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hF
  have hlh : logHeight₁ x < 1 / (((d : ℝ) + 1) * ((M : ℝ) + 1)) * finrank ℚ F := by
    rwa [ht, div_lt_iff₀ hn] at hlt
  have v_le_bound_expr : ((M : ℝ) + 1) * (1 / (((d : ℝ) + 1) * ((M : ℝ) + 1)) * finrank ℚ F) =
      finrank ℚ F / (d + 1) := by
    field_simp
  have h_valuation_bound_5 : (finrank ℚ F : ℝ) / (d + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  calc ((M : ℝ) + 1) * logHeight₁ x
      < ((M : ℝ) + 1) * (1 / (((d : ℝ) + 1) * ((M : ℝ) + 1)) * finrank ℚ F) := by
        gcongr
    _ = finrank ℚ F / (d + 1) := v_le_bound_expr
    _ < 1 := h_valuation_bound_5

end valuation_height_bounds_4
