module
public import Proofs.faltings_height_weierstrass

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Height

private lemma j_invariant_norm_bounds (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) :
    max 1 ‖V.c₄ ^ 3 / V.Δ‖ ≤ curve_invariant_max_norm V / ‖V.Δ‖ ∧
      curve_invariant_max_norm V / ‖V.Δ‖ ≤ 1729 * max 1 ‖V.c₄ ^ 3 / V.Δ‖ := by
  have hD : 0 < ‖V.Δ‖ := norm_pos_iff.mpr hV
  have hrel := V.c_relation
  have h_1728_ne_zero : ‖(1728 : ℂ) * V.Δ‖ = 1728 * ‖V.Δ‖ := by
    rw [norm_mul]; norm_num
  have ha : ‖V.c₄ ^ 3‖ ≤ ‖V.c₆ ^ 2‖ + 1728 * ‖V.Δ‖ := by
    rw [← h_1728_ne_zero]
    calc ‖V.c₄ ^ 3‖ = ‖V.c₆ ^ 2 + 1728 * V.Δ‖ := by rw [hrel]; ring_nf
      _ ≤ _ := norm_add_le _ _
  have hb : ‖V.c₆ ^ 2‖ ≤ ‖V.c₄ ^ 3‖ + 1728 * ‖V.Δ‖ := by
    rw [← h_1728_ne_zero]
    calc ‖V.c₆ ^ 2‖ = ‖V.c₄ ^ 3 + -(1728 * V.Δ)‖ := by rw [hrel]; ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_neg])
  have hab : 1728 * ‖V.Δ‖ ≤ ‖V.c₄ ^ 3‖ + ‖V.c₆ ^ 2‖ := by
    rw [← h_1728_ne_zero, hrel, sub_eq_add_neg]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  rw [norm_pow, norm_pow] at ha hb hab
  have hj : ‖V.c₄ ^ 3 / V.Δ‖ = ‖V.c₄‖ ^ 3 / ‖V.Δ‖ := by rw [norm_div, norm_pow]
  rw [hj]
  unfold curve_invariant_max_norm
  set a := ‖V.c₄‖ ^ 3
  set b := ‖V.c₆‖ ^ 2
  have ha0 : 0 ≤ a := by positivity
  constructor
  · refine max_le ?_ ?_
    · rw [le_div_iff₀ hD, one_mul]
      rcases le_total a b with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · exact div_le_div_of_nonneg_right (le_max_left _ _) hD.le
  · rw [div_le_iff₀ hD]
    have hm : a / ‖V.Δ‖ ≤ max 1 (a / ‖V.Δ‖) := le_max_right _ _
    have hm1 : 1 ≤ max 1 (a / ‖V.Δ‖) := le_max_left _ _
    have hae : a = a / ‖V.Δ‖ * ‖V.Δ‖ := by field_simp
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith

private lemma log_height_inequality_valuation_height_bounds_5 (hL : archimedean_height_power_inequality) {C : ℝ}
    (hU : ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
      complex_archimedean_height_factor W ≤ C * curve_invariant_max_norm W ^ (-(1 / 6 : ℝ)) * (1 + log (curve_invariant_max_norm W / ‖W.Δ‖)))
    (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) :
    log (max 1 ‖V.c₄ ^ 3 / V.Δ‖) + log (‖V.Δ‖ * complex_archimedean_height_factor V ^ 6) ≤
      6 * log C + 6 * log (1 + log 1729 + log (max 1 ‖V.c₄ ^ 3 / V.Δ‖)) := by
  obtain ⟨hmt, htm⟩ := j_invariant_norm_bounds V hV
  set m := max 1 ‖V.c₄ ^ 3 / V.Δ‖ with m_def
  set S := curve_invariant_max_norm V
  set D := ‖V.Δ‖
  set A := complex_archimedean_height_factor V
  have hm1 : 1 ≤ m := le_max_left _ _
  have hD : 0 < D := norm_pos_iff.mpr hV
  have flat_subproperty_from_valuation_separation : 1 ≤ S / D := hm1.trans hmt
  have hS : 0 < S := by
    have := (le_div_iff₀ hD).mp flat_subproperty_from_valuation_separation
    linarith
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS _
  have hlt : 0 ≤ log (S / D) := log_nonneg flat_subproperty_from_valuation_separation
  have hA : 0 < A := hp.trans_le (hL V hV)
  have hAU := hU V hV
  have hC : 0 < C := by
    by_contra hC
    have : C * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / D)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hC) hp.le)
        (by linarith)
    linarith
  have house_pow_le_pow_house : (S ^ (-(1 / 6 : ℝ))) ^ 6 = S⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hS.le]
    norm_num
    exact rpow_neg_one S
  have h_a_pow_bound : A ^ 6 ≤ C ^ 6 * S⁻¹ * (1 + log (S / D)) ^ 6 := by
    calc A ^ 6 ≤ (C * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / D))) ^ 6 :=
          pow_le_pow_left₀ hA.le hAU 6
      _ = _ := by rw [mul_pow, mul_pow, house_pow_le_pow_house]
  have v_le_bound_expr : m * (D * A ^ 6) ≤ (C * (1 + log (S / D))) ^ 6 := by
    have h_mul_bound : m * D ≤ S := by
      have := (le_div_iff₀ hD).mp hmt
      linarith
    calc m * (D * A ^ 6) = (m * D) * A ^ 6 := by ring
      _ ≤ S * A ^ 6 := mul_le_mul_of_nonneg_right h_mul_bound (by positivity)
      _ ≤ S * (C ^ 6 * S⁻¹ * (1 + log (S / D)) ^ 6) := mul_le_mul_of_nonneg_left h_a_pow_bound hS.le
      _ = (C * (1 + log (S / D))) ^ 6 := by field_simp
  have hpos : 0 < m * (D * A ^ 6) := by positivity
  have nonvanishing_log_representation := log_le_log hpos v_le_bound_expr
  rw [log_mul (by positivity) (by positivity), log_pow, log_mul hC.ne' (by positivity)] at nonvanishing_log_representation
  have h_max_lt : log (1 + log (S / D)) ≤ log (1 + log 1729 + log m) := by
    refine log_le_log (by linarith) ?_
    have : log (S / D) ≤ log (1729 * m) := log_le_log (by linarith) htm
    rw [log_mul (by norm_num) (by positivity)] at this
    linarith
  push_cast at nonvanishing_log_representation
  linarith

private lemma sum_embeddings_log_bound {F : Type} [Field F] [NumberField F] (x : F) :
    ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖) ≤ logHeight₁ x := by
  classical
  have heq : ∑ σ : F →+* ℂ, log (max 1 ‖σ x‖) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w x) := by
    rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hc : ∀ σ ∈ ({σ | InfinitePlace.mk σ = w} : Finset (F →+* ℂ)),
        log (max 1 ‖σ x‖) = log⁺ (w x) := by
      intro σ hσ
      rw [← (Finset.mem_filter.mp hσ).2, InfinitePlace.apply, posLog_eq_log_max_one (norm_nonneg _)]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  rw [heq, NumberField.logHeight₁_eq]
  exact le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)

private lemma log_sum_inequality_valuation_height_bounds_5 {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (y : ι → ℝ) (hy : ∀ i ∈ s, 0 < y i) :
    ∑ i ∈ s, log (y i) ≤ s.card * log ((∑ i ∈ s, y i) / s.card) := by
  have hn : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have left_kernel_of_one_minus_eps := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹)
    (p := y) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']) (fun i hi ↦ hy i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at left_kernel_of_one_minus_eps
  rw [div_eq_inv_mul]
  calc ∑ i ∈ s, log (y i) = s.card * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, log (y i)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps hn.le

theorem main_result_96 : conjecture_chain_a_b_c := by
  intro hL ⟨C, hU⟩
  refine ⟨6 * log C + 6 * log (1 + log 1729), fun F _ _ W hW ↦ ?_⟩
  set K₀ : ℝ := 1 + log 1729 with hK₀
  have k0_ge_one : 1 ≤ K₀ := by
    have : 0 ≤ log (1729 : ℝ) := log_nonneg (by norm_num)
    linarith
  set d : ℝ := (finrank ℚ F : ℝ) with d_finrank
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hcard : ((Finset.univ : Finset (F →+* ℂ)).card : ℝ) = d := by
    rw [Finset.card_univ, NumberField.Embeddings.card]
  set m : (F →+* ℂ) → ℝ := fun σ ↦ log (max 1 ‖σ (j_invariant_variant W)‖) with m_def
  have hm0 : ∀ σ, 0 ≤ m σ := fun σ ↦ log_nonneg (le_max_left _ _)
  have hσ : ∀ σ : F →+* ℂ, m σ + log (‖σ W.Δ‖ * complex_archimedean_height_factor (W.map σ) ^ 6) ≤
      6 * log C + 6 * log (K₀ + m σ) := by
    intro σ
    have hV : (W.map σ).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero σ).mpr hW
    have h := log_height_inequality_valuation_height_bounds_5 hL hU (W.map σ) hV
    have hj : σ (j_invariant_variant W) = (W.map σ).c₄ ^ 3 / (W.map σ).Δ := by
      simp [j_invariant_variant, map_div₀, map_pow, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
    rw [WeierstrassCurve.map_Δ] at h
    simp only [m_def, hj, WeierstrassCurve.map_Δ] at h ⊢
    exact h
  set matrix_cubic_relation_consequences := ∑ σ : F →+* ℂ, m σ with h_sum_def
  set archimedean_height_sum := ∑ σ : F →+* ℂ, log (‖σ W.Δ‖ * complex_archimedean_height_factor (W.map σ) ^ 6) with h_sum_def_2
  have hsum : matrix_cubic_relation_consequences + archimedean_height_sum ≤ d * (6 * log C) + 6 * ∑ σ : F →+* ℂ, log (K₀ + m σ) := by
    rw [h_sum_def, h_sum_def_2, ← Finset.sum_add_distrib, Finset.mul_sum]
    calc _ ≤ ∑ σ : F →+* ℂ, (6 * log C + 6 * log (K₀ + m σ)) := Finset.sum_le_sum fun σ _ ↦ hσ σ
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have kernel_nonzero : (Finset.univ : Finset (F →+* ℂ)).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, NumberField.Embeddings.card]
    exact Module.finrank_pos
  have left_kernel_of_one_minus_eps := log_sum_inequality_valuation_height_bounds_5 Finset.univ kernel_nonzero (fun σ ↦ K₀ + m σ)
    (fun σ _ ↦ by have := hm0 σ; linarith)
  rw [hcard, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at left_kernel_of_one_minus_eps
  have h_sieve_weight : (d * K₀ + matrix_cubic_relation_consequences) / d = K₀ + matrix_cubic_relation_consequences / d := by field_simp
  rw [h_sieve_weight] at left_kernel_of_one_minus_eps
  have h_approx_bound_13 : matrix_cubic_relation_consequences / d ≤ ht (j_invariant_variant W) := by
    unfold ht
    exact div_le_div_of_nonneg_right (sum_embeddings_log_bound (j_invariant_variant W)) hd.le
  have ht_nonneg : 0 ≤ ht (j_invariant_variant W) := div_nonneg (zero_le_logHeight₁ _) hd.le
  have h_sum_nonneg_3 : 0 ≤ matrix_cubic_relation_consequences := Finset.sum_nonneg fun σ _ ↦ hm0 σ
  have nonvanishing_log_representation : log (K₀ + matrix_cubic_relation_consequences / d) ≤ log K₀ + log (1 + ht (j_invariant_variant W)) := by
    rw [← log_mul (by linarith) (by linarith)]
    refine log_le_log (by positivity) ?_
    nlinarith
  have h_sum_bound_12 : matrix_cubic_relation_consequences + archimedean_height_sum ≤ d * (6 * log C + 6 * (log K₀ + log (1 + ht (j_invariant_variant W)))) := by
    nlinarith
  unfold faltings_height_valuation_height_bounds_5_3 faltings_height_valuation_height_bounds_5_2
  rw [← h_sum_def_2]
  change naive_height W + matrix_cubic_relation_consequences / d ≤ _
  have : (matrix_cubic_relation_consequences + archimedean_height_sum) / d ≤ 6 * log C + 6 * (log K₀ + log (1 + ht (j_invariant_variant W))) :=
    (div_le_iff₀ hd).mpr (by linarith)
  rw [add_div] at this
  linarith

end valuation_height_bounds_3
