module
public import Proofs.subspace_theorem_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.germ_implication_f
open NumberField Module Height

theorem log_height_bound_via_norms (hl : main_hypotheses_bundle_main_approximation_theorem) {F : Type} [Field F] [NumberField F] {n q m : ℕ}
    (σ : Fin (n + 1) → F) (β : Fin q → F) (c : valuation_subring_data_reduced_basis_valuation F → Fin q) (N : ℕ+) (hσ : σ 0 ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (hb : ∀ (w : valuation_subring_data_reduced_basis_valuation F) l, w.norm (σ l * β (c w) ^ m) ≤ w.bound N) :
    logHeight σ ≤ m * (∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, -Real.log (w.norm (β (c w)))) + 2 * finrank ℚ F * Real.log (N : ℕ) ∧
      -(2 * finrank ℚ F * Real.log (N : ℕ)) ≤ m * ∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, -Real.log (w.norm (β (c w))) := by
  obtain ⟨hmul, -, H_product_rule, hsum, h_approx_bound_16⟩ := hl F
  have hpos : ∀ (w : valuation_subring_data_reduced_basis_valuation F) (x : F), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (hmul w x x).2.2.1 fun h => hx (((hmul w x x).2.2.2.1).1 h.symm)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ w : valuation_subring_data_reduced_basis_valuation F, w.norm 1 = 1 := by
    intro w
    have h := (hmul w 1 1).1
    rw [mul_one] at h
    have h0 := (hpos w 1 one_ne_zero).ne'
    exact mul_left_cancel₀ h0 (by rw [mul_one, ← h])
  have house_pow_le_pow_house : ∀ (w : valuation_subring_data_reduced_basis_valuation F) (x : F) (k : ℕ), w.norm (x ^ k) = w.norm x ^ k := by
    intro w x k
    induction k with
    | zero => simp [house_one_le_one_house_function_and_theta_polynomials]
    | succ k ih => rw [pow_succ, (hmul w _ _).1, ih, pow_succ]
  have hb' : ∀ (w : valuation_subring_data_reduced_basis_valuation F) l, w.norm (σ l) * w.norm (β (c w)) ^ m ≤ w.bound N := fun w l => by
    simpa [(hmul w _ _).1, house_pow_le_pow_house] using hb w l
  have hfin : ∀ x : F, x ≠ 0 → (fun w : valuation_subring_data_reduced_basis_valuation F => Real.log (w.norm x)).support.Finite := fun x hx =>
    (H_product_rule x hx).1.subset fun w hw h => hw (by simp [h])
  have hL : (fun w : valuation_subring_data_reduced_basis_valuation F => Real.log (w.norm (β (c w)))).support.Finite :=
    (Set.finite_iUnion fun i => hfin (β i) (hβ i)).subset fun w hw => Set.mem_iUnion.2 ⟨c w, hw⟩
  have h_support_finite_12 : (fun w : valuation_subring_data_reduced_basis_valuation F => (m : ℝ) * -Real.log (w.norm (β (c w)))).support.Finite :=
    hL.subset fun w hw h => hw (by simp only at h; simp [h])
  have valuation_bound_submodule_2 : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hB : (fun w : valuation_subring_data_reduced_basis_valuation F => Real.log (w.bound N)).support.Finite :=
    (H_product_rule _ valuation_bound_submodule_2).1.subset fun w hw h => hw (by
      simp [valuation_subring_data_reduced_basis_valuation.bound, h])
  have ideal_restriction_norm_bound : ∀ w : valuation_subring_data_reduced_basis_valuation F, Real.log (w.norm (σ 0)) + m * Real.log (w.norm (β (c w))) ≤ Real.log (w.bound N) := by
    intro w
    have h0 := hpos w _ hσ
    have h1 := pow_pos (hpos w _ (hβ (c w))) m
    rw [← Real.log_pow, ← Real.log_mul h0.ne' h1.ne']
    exact Real.log_le_log (mul_pos h0 h1) (hb' w 0)
  have h_support_finite_6 : (fun w : valuation_subring_data_reduced_basis_valuation F => (m : ℝ) * Real.log (w.norm (β (c w)))).support.Finite :=
    hL.subset fun w hw h => hw (by simp only at h; simp [h])
  have h_finsum_bound := finsum_le_finsum (((hfin _ hσ).union h_support_finite_6).subset (Function.support_add _ _)) hB ideal_restriction_norm_bound
  rw [finsum_add_distrib (hfin _ hσ) h_support_finite_6, (H_product_rule _ hσ).2, hsum, ← mul_finsum] at h_finsum_bound
  have hsup : ∀ w : valuation_subring_data_reduced_basis_valuation F, 0 < ⨆ l, w.norm (σ l) := fun w =>
    lt_of_lt_of_le (hpos w _ hσ) (le_ciSup (Set.finite_range fun l => w.norm (σ l)).bddAbove 0)
  have bound_monotone_exponent : ∀ w : valuation_subring_data_reduced_basis_valuation F,
      Real.log (⨆ l, w.norm (σ l)) ≤ Real.log (w.bound N) + m * -Real.log (w.norm (β (c w))) := by
    intro w
    have h1 := pow_pos (hpos w _ (hβ (c w))) m
    have hle : (⨆ l, w.norm (σ l)) ≤ w.bound N / w.norm (β (c w)) ^ m :=
      ciSup_le fun l => (le_div_iff₀ h1).2 (hb' w l)
    have hB0 : 0 < w.bound N := lt_of_lt_of_le (mul_pos (hpos w _ hσ) h1) (hb' w 0)
    calc Real.log (⨆ l, w.norm (σ l)) ≤ Real.log (w.bound N / w.norm (β (c w)) ^ m) :=
          Real.log_le_log (hsup w) hle
      _ = _ := by rw [Real.log_div hB0.ne' h1.ne', Real.log_pow]; ring
  have hS : (fun w : valuation_subring_data_reduced_basis_valuation F => Real.log (⨆ l, w.norm (σ l))).support.Finite := by
    refine (Set.Finite.biUnion (Set.toFinite {l | σ l ≠ 0}) fun l hl => (H_product_rule _ hl).1).subset ?_
    intro w hw
    by_contra h
    simp only [Set.mem_iUnion, not_exists] at h
    replace h : ∀ l, σ l ≠ 0 → w.norm (σ l) = 1 := fun l hl => not_not.1 (h l hl)
    have h1 : ∀ l, w.norm (σ l) ≤ 1 := fun l => by
      by_cases hl : σ l = 0
      · rw [(hmul w (σ l) 1).2.2.2.1.2 hl]; exact zero_le_one
      · exact (h l hl).le
    have : (⨆ l, w.norm (σ l)) = 1 :=
      le_antisymm (ciSup_le h1) ((h 0 hσ).symm.le.trans (le_ciSup (Set.finite_range fun l => w.norm (σ l)).bddAbove 0))
    exact hw (by simp [this])
  have h_finsum_le := finsum_le_finsum hS ((hB.union h_support_finite_12).subset (Function.support_add _ _)) bound_monotone_exponent
  rw [finsum_add_distrib hB h_support_finite_12, hsum, ← mul_finsum] at h_finsum_le
  rw [h_approx_bound_16 (Fin (n + 1)) σ fun h => hσ (congrFun h 0), finsum_neg_distrib]
  constructor
  · rw [finsum_neg_distrib] at h_finsum_le
    linarith
  · linarith

end bounded_height_framework.distance_completeness.germ_implication_f
