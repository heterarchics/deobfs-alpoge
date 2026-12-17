import Mathlib
import Proofs.integrality_nullspace_patching

set_option autoImplicit false

noncomputable section

namespace almost_complex_lattice_automorphic.W

open MvPolynomial MeasureTheory
open scoped Nat

def log12_plus_one : ℝ := Real.log 12 + 1

theorem strip_volume_formula (s t : ℝ) (hst : s ≤ t) :
    volume {z : ℂ | s < z.re ∧ z.re ≤ t ∧ -1 ≤ z.im ∧ z.im ≤ 1} = ENNReal.ofReal (2 * (t - s)) := by
  have h : {z : ℂ | s < z.re ∧ z.re ≤ t ∧ -1 ≤ z.im ∧ z.im ≤ 1} =
      Complex.measurableEquivRealProd ⁻¹' (Set.Ioc s t ×ˢ Set.Icc (-1) 1) := by
    ext z
    simp [Complex.measurableEquivRealProd_apply, and_assoc]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ioc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem separated_points_in_large_set (E : Set ℂ) (h_trans_2 : E ⊆ Metric.closedBall 0 1) (h_eval_eq_17 : 2 ≤ volume E) (N : ℕ) :
    ∃ a : ℕ → ℂ, (∀ k ≤ N, a k ∈ E) ∧
      ∀ k ≤ N, ∀ l ≤ N, |(k : ℝ) - l| * (1 / (2 * N + 1)) ≤ ‖a k - a l‖ := by
  have hnorm : ∀ z ∈ E, ‖z‖ ≤ 1 := fun z hz => by simpa using h_trans_2 hz
  have hball : volume (Metric.closedBall (0 : ℂ) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hfin : ∀ s : ℝ, volume (E ∩ {z : ℂ | z.re ≤ s}) ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top hball (measure_mono (Set.inter_subset_left.trans h_trans_2))
  set F : ℝ → ℝ := fun s => (volume (E ∩ {z : ℂ | z.re ≤ s})).toReal with hF
  have hmono : Monotone F := by
    intro s t hst
    exact ENNReal.toReal_mono (hfin t)
      (measure_mono (Set.inter_subset_inter_right _ fun z (hz : z.re ≤ s) => hz.trans hst))
  have hlip : ∀ s t, s ≤ t → F t ≤ F s + 2 * (t - s) := by
    intro s t hst
    have sub : E ∩ {z : ℂ | z.re ≤ t} ⊆
        (E ∩ {z : ℂ | z.re ≤ s}) ∪ {z : ℂ | s < z.re ∧ z.re ≤ t ∧ -1 ≤ z.im ∧ z.im ≤ 1} := by
      rintro z ⟨h_z_bounded, hzt⟩
      have h_intro_78 : z.re ≤ t := hzt
      by_cases hzs : z.re ≤ s
      · exact Or.inl ⟨h_z_bounded, hzs⟩
      · have hasFDeriv_im_of_hasDerivAt := (Complex.abs_im_le_norm z).trans (hnorm z h_z_bounded)
        exact Or.inr ⟨not_le.1 hzs, h_intro_78, (abs_le.1 hasFDeriv_im_of_hasDerivAt).1, (abs_le.1 hasFDeriv_im_of_hasDerivAt).2⟩
    have h1 := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
    rw [strip_volume_formula s t hst] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin s, ENNReal.ofReal_ne_top⟩) h1
    rw [ENNReal.toReal_add (hfin s) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h2
    exact h2
  have hcont : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun s t => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total s t with h | h
    · have e1 : |F s - F t| = F t - F s := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hmono h])
      have e2 : |s - t| = t - s := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      rw [e1, e2]; push_cast; linarith [hlip s t h]
    · have e1 : |F s - F t| = F s - F t := abs_of_nonneg (by linarith [hmono h])
      have e2 : |s - t| = s - t := abs_of_nonneg (by linarith)
      rw [e1, e2]; push_cast; linarith [hlip t s h]
  have hF0 : F (-2) = 0 := by
    have h0 : E ∩ {z : ℂ | z.re ≤ -2} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hasFDeriv_re_of_hasDerivAt
      have := (Complex.abs_re_le_norm z).trans (hnorm z hz)
      linarith [(abs_le.1 this).1]
    show (volume (E ∩ {z : ℂ | z.re ≤ -2})).toReal = 0
    rw [h0, measure_empty, ENNReal.toReal_zero]
  have zmod_two_2 : 2 ≤ F 2 := by
    have h2 : E ∩ {z : ℂ | z.re ≤ 2} = E := Set.inter_eq_left.2 fun z hz => by
      have := (Complex.re_le_norm z).trans (hnorm z hz)
      show z.re ≤ 2
      linarith
    show 2 ≤ (volume (E ∩ {z : ℂ | z.re ≤ 2})).toReal
    rw [h2]
    have hEfin : volume E ≠ ⊤ := ne_top_of_le_ne_top hball (measure_mono h_trans_2)
    have := ENNReal.toReal_mono hEfin h_eval_eq_17
    simpa using this
  have extended_node_to_base : ∀ α β : ℝ, 0 ≤ α → α < β → β ≤ F 2 → ∃ z ∈ E, α ≤ F z.re ∧ F z.re ≤ β := by
    intro α β hα hαβ hβ
    have h_card_icc : ContinuousOn F (Set.Icc (-2) 2) := hcont.continuousOn
    obtain ⟨property_B_monotone_in_R, -, hsa⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2) h_card_icc
      ⟨by rw [hF0]; exact hα, hαβ.le.trans hβ⟩
    obtain ⟨block_extract_lower_right, -, quadratic_form_bound_by_rank⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 2) h_card_icc
      ⟨by rw [hF0]; exact hα.trans hαβ.le, hβ⟩
    have hex : ∃ z ∈ E, property_B_monotone_in_R < z.re ∧ z.re ≤ block_extract_lower_right := by
      by_contra H
      push Not at H
      have hsub : E ∩ {z : ℂ | z.re ≤ block_extract_lower_right} ⊆ E ∩ {z : ℂ | z.re ≤ property_B_monotone_in_R} := by
        rintro z ⟨hz, hzb⟩
        have h_z_in_ball : z.re ≤ block_extract_lower_right := hzb
        refine ⟨hz, ?_⟩
        show z.re ≤ property_B_monotone_in_R
        by_contra h'
        exact absurd h_z_in_ball (not_le.2 (H z hz (not_le.1 h')))
      have hle : F block_extract_lower_right ≤ F property_B_monotone_in_R := ENNReal.toReal_mono (hfin property_B_monotone_in_R) (measure_mono hsub)
      linarith
    obtain ⟨z, hz, h1, h2⟩ := hex
    refine ⟨z, hz, ?_, ?_⟩
    · rw [← hsa]; exact hmono h1.le
    · rw [← quadratic_form_bound_by_rank]; exact hmono h2
  set δ : ℝ := 1 / (2 * N + 1) with hδ
  have hpos : 0 < δ := by positivity
  have intro_2 : ∀ k, k ≤ N → ∃ z ∈ E, 2 * k * (2 * δ) ≤ F z.re ∧ F z.re ≤ (2 * k + 1) * (2 * δ) := by
    intro k hk
    refine extended_node_to_base _ _ (by positivity) (by nlinarith) ?_
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast hk
    have h_divisibility_4 : (2 * (N : ℝ) + 1) * (2 * δ) = 2 := by
      rw [hδ]; field_simp
    calc (2 * (k : ℝ) + 1) * (2 * δ) ≤ (2 * N + 1) * (2 * δ) := by gcongr
      _ = 2 := h_divisibility_4
      _ ≤ F 2 := zmod_two_2
  choose! a h_root_set hlo hhi using intro_2
  refine ⟨a, h_root_set, ?_⟩
  have key : ∀ k l, k ≤ N → l ≤ N → k < l → ((l : ℝ) - k) * δ ≤ ‖a l - a k‖ := by
    intro k l hk hl exists_compatible_beta
    have kl_lower_bound : (k : ℝ) + 1 ≤ l := by exact_mod_cast exists_compatible_beta
    have hm := mul_nonneg (sub_nonneg.2 kl_lower_bound) hpos.le
    have hdiff : ((l : ℝ) - k) * (2 * δ) ≤ F (a l).re - F (a k).re := by
      nlinarith [hlo l hl, hhi k hk]
    have hasFDeriv_re_of_hasDerivAt : (a k).re < (a l).re := by
      by_contra H
      push Not at H
      have := hmono H
      nlinarith
    have h3 := hlip _ _ hasFDeriv_re_of_hasDerivAt.le
    have hn : (a l).re - (a k).re ≤ ‖a l - a k‖ := by
      rw [← Complex.sub_re]; exact Complex.re_le_norm _
    nlinarith
  intro k hk l hl
  rcases lt_trichotomy k l with exists_compatible_beta | rfl | exists_compatible_beta
  · have h1 := key k l hk hl exists_compatible_beta
    have kl_lower_bound : (k : ℝ) ≤ l := by exact_mod_cast exists_compatible_beta.le
    rw [abs_sub_comm, abs_of_nonneg (by linarith), norm_sub_rev]
    exact h1
  · simp
  · have h1 := key l k hl hk exists_compatible_beta
    have kl_lower_bound : (l : ℝ) ≤ k := by exact_mod_cast exists_compatible_beta.le
    rw [abs_of_nonneg (by linarith)]
    exact h1

theorem product_abs_diff_equals_factorial (n : ℕ) : ∏ j ∈ Finset.range n, |(n : ℝ) - j| = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul]
    have h : ∀ j ∈ Finset.range n, |((n + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)| = |(n : ℝ) - j| := by
      intro j _
      congr 1
      push_cast
      ring
    rw [Finset.prod_congr rfl h, ih, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast
    ring

theorem product_erase_factorial_identity (N : ℕ) : ∀ i ≤ N,
    ∏ j ∈ (Finset.range (N + 1)).erase i, |(i : ℝ) - j| = (i ! : ℝ) * ((N - i) ! : ℝ) := by
  induction N with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  | succ N ih =>
    intro i hi
    rcases Nat.lt_or_ge i (N + 1) with h | h
    · have epsilon_bound_v2 : i ≤ N := by omega
      rw [Finset.range_add_one,   Finset.erase_insert_of_ne (by omega : N + 1 ≠ i),
        Finset.prod_insert (by    simp), ih i epsilon_bound_v2]
      rw [show N + 1 - i = (N     - i) + 1 by omega, Nat.factorial_succ]
      have hi' : (i : ℝ) ≤ N :=   by exact_mod_cast epsilon_bound_v2
      rw [abs_of_nonpos (by push_cast; linarith)]
      push_cast [Nat.cast_sub     epsilon_bound_v2]
      ring
    · obtain rfl : i = N + 1 := by omega
      rw [Finset.range_add_one, Finset.erase_insert (by simp), product_abs_diff_equals_factorial]
      simp

theorem binomial_reciprocal_sum (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (1 : ℝ) / ((i ! : ℝ) * ((N - i) ! : ℝ)) = 2 ^ N / (N ! : ℝ) := by
  have h : ∀ i ∈ Finset.range (N + 1),
      (1 : ℝ) / ((i ! : ℝ) * ((N - i) ! : ℝ)) = (N.choose i : ℝ) / (N ! : ℝ) := by
    intro i hi
    have epsilon_bound_v2 : i ≤ N := by simp at hi; omega
    rw [Nat.cast_choose (K := ℝ) epsilon_bound_v2]
    have h1 : (i ! : ℝ) ≠ 0 := by positivity
    have h2 : ((N - i) ! : ℝ) ≠ 0 := by positivity
    have h3 : (N ! : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

theorem polynomial_evaluation_bound_patching_and_fixed_points (N : ℕ) (q : Polynomial ℂ) (a : ℕ → ℂ) (δ C : ℝ) (x : ℂ) (hδ : 0 < δ)
    (hq : q.natDegree ≤ N) (ha : ∀ k ≤ N, ∀ l ≤ N, |(k : ℝ) - l| * δ ≤ ‖a k - a l‖)
    (hC : ∀ k ≤ N, ‖q.eval (a k)‖ ≤ C) (hx : ∀ l ≤ N, ‖x - a l‖ ≤ 2) :
    ‖q.eval x‖ ≤ C * ((2 / δ) ^ N * (2 ^ N / (N ! : ℝ))) := by
  classical
  have hmem : ∀ k, k ∈ Finset.range (N + 1) ↔ k ≤ N := fun k => by simp
  have hinj : Set.InjOn a (Finset.range (N + 1) : Set ℕ) := by
    intro k hk l hl exists_compatible_beta
    by_contra kernel_nonzero
    have h1 := ha k ((hmem k).1 hk) l ((hmem l).1 hl)
    rw [exists_compatible_beta, sub_self, norm_zero] at h1
    have h2 : (0 : ℝ) < |(k : ℝ) - l| * δ :=
      mul_pos (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast kernel_nonzero))) hδ
    linarith
  have total_coeff_degree : q.degree < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]
    exact (Polynomial.degree_le_of_natDegree_le hq).trans_lt (by exact_mod_cast Nat.lt_succ_self N)
  have hq' := Lagrange.eq_interpolate hinj total_coeff_degree
  have hbasis : ∀ i, (Lagrange.basis (Finset.range (N + 1)) a i).eval x =
      ∏ j ∈ (Finset.range (N + 1)).erase i, ((a i - a j)⁻¹ * (x - a j)) := by
    intro i
    rw [Lagrange.basis, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Lagrange.basisDivisor]
  have heval : q.eval x = ∑ i ∈ Finset.range (N + 1),
      q.eval (a i) * ∏ j ∈ (Finset.range (N + 1)).erase i, ((a i - a j)⁻¹ * (x - a j)) := by
    conv_lhs => rw [hq']
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hbasis]
  have valuation_compat_2 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have log_height_bound_2 : ∀ i ∈ Finset.range (N + 1),
      ‖q.eval (a i) * ∏ j ∈ (Finset.range (N + 1)).erase i, ((a i - a j)⁻¹ * (x - a j))‖ ≤
        C * ∏ j ∈ (Finset.range (N + 1)).erase i, (2 / δ / |(i : ℝ) - j|) := by
    intro i hi
    have epsilon_bound_v2 := (hmem i).1 hi
    rw [norm_mul, norm_prod]
    refine mul_le_mul (hC i epsilon_bound_v2) (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j hj => ?_)
      (Finset.prod_nonneg fun j _ => norm_nonneg _) valuation_compat_2
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have h_power_eq_2 := (hmem j).1 (Finset.mem_of_mem_erase hj)
    have hpos : 0 < |(i : ℝ) - j| * δ :=
      mul_pos (abs_pos.2 (sub_ne_zero.2 (by exact_mod_cast hji.symm))) hδ
    have hsep := ha i epsilon_bound_v2 j h_power_eq_2
    rw [norm_mul, norm_inv, ← div_eq_inv_mul, div_div, mul_comm δ]
    gcongr
    exact hx j h_power_eq_2
  have H_product_rule : ∀ i ∈ Finset.range (N + 1),
      ∏ j ∈ (Finset.range (N + 1)).erase i, (2 / δ / |(i : ℝ) - j|) =
        (2 / δ) ^ N * (1 / ((i ! : ℝ) * ((N - i) ! : ℝ))) := by
    intro i hi
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range,
      product_erase_factorial_identity N i ((hmem i).1 hi), Nat.add_sub_cancel]
    ring
  calc ‖q.eval x‖ ≤ ∑ i ∈ Finset.range (N + 1),
        ‖q.eval (a i) * ∏ j ∈ (Finset.range (N + 1)).erase i, ((a i - a j)⁻¹ * (x - a j))‖ := by
        rw [heval]; exact norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (N + 1), C * ∏ j ∈ (Finset.range (N + 1)).erase i, (2 / δ / |(i : ℝ) - j|) :=
        Finset.sum_le_sum log_height_bound_2
    _ = ∑ i ∈ Finset.range (N + 1), C * (2 / δ) ^ N * (1 / ((i ! : ℝ) * ((N - i) ! : ℝ))) :=
        Finset.sum_congr rfl fun i hi => by rw [H_product_rule i hi]; ring
    _ = C * ((2 / δ) ^ N * (2 ^ N / (N ! : ℝ))) := by
        rw [← Finset.mul_sum, binomial_reciprocal_sum]; ring

theorem exponential_growth_bound_patching_and_fixed_points (N : ℕ) :
    (2 * (2 * (N : ℝ) + 1)) ^ N * (2 ^ N / (N ! : ℝ)) ≤ Real.exp (log12_plus_one * N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have term_hjesdr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [mul_div_assoc', ← mul_pow]
    have he : Real.exp (log12_plus_one *     N) = 12 ^ N * Real.exp N := by
      rw [show log12_plus_one * N = N *      Real.log 12 + N by simp only [log12_plus_one]; ring, Real.exp_add,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [he]
    calc (2 * (2 * (N : ℝ) + 1) *     2) ^ N / (N ! : ℝ) ≤ (12 * N) ^ N / (N ! : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ (by  positivity) (by linarith) N
      _ = 12 ^ N * ((N : ℝ) ^ N /     (N ! : ℝ)) := by rw [mul_pow, mul_div_assoc]
      _ ≤ 12 ^ N * Real.exp N := by
          gcongr; exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N

theorem polynomial_bound_on_large_measure_set (q : Polynomial ℂ) (E : Set ℂ) (C : ℝ) (N : ℕ) (hq : q.natDegree ≤ N)
    (h_trans_2 : E ⊆ Metric.closedBall 0 1) (h_eval_eq_17 : 2 ≤ volume E) (hC : ∀ z ∈ E, ‖q.eval z‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ Real.exp (log12_plus_one * N) * C := by
  obtain ⟨a, h_root_set, hsep⟩ := separated_points_in_large_set E h_trans_2 h_eval_eq_17 N
  have hnorm : ∀ w ∈ E, ‖w‖ ≤ 1 := fun w hw => by simpa using h_trans_2 hw
  have hC' : ∀ k ≤ N, ‖q.eval (a k)‖ ≤ C := fun k hk => hC _ (h_root_set k hk)
  have hx : ∀ l ≤ N, ‖z - a l‖ ≤ 2 := fun l hl =>
    (norm_sub_le _ _).trans (by linarith [hnorm _ (h_root_set l hl)])
  have hδ : (0 : ℝ) < 1 / (2 * N + 1) := by positivity
  have hL := polynomial_evaluation_bound_patching_and_fixed_points N q a _ C z hδ hq hsep hC' hx
  have valuation_compat_2 : 0 ≤ C := (norm_nonneg _).trans (hC' 0 (Nat.zero_le _))
  have h_factorization_9 : 2 / (1 / (2 * (N : ℝ) + 1)) = 2 * (2 * N + 1) := by field_simp
  rw [h_factorization_9] at hL
  calc ‖q.eval z‖ ≤ C * ((2 * (2 * (N : ℝ) + 1)) ^ N * (2 ^ N / (N ! : ℝ))) := hL
    _ ≤ C * Real.exp (log12_plus_one * N) := mul_le_mul_of_nonneg_left (exponential_growth_bound_patching_and_fixed_points N) valuation_compat_2
    _ = Real.exp (log12_plus_one * N) * C := mul_comm _ _

theorem polynomial_bound_outside_small_set (q : Polynomial ℂ) (T : Set ℂ) (C : ℝ) (N : ℕ) (hq : q.natDegree ≤ N)
    (hT : volume T ≤ 1) (hC : ∀ z : ℂ, ‖z‖ ≤ 1 → z ∉ T → ‖q.eval z‖ ≤ C)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖q.eval z‖ ≤ Real.exp (log12_plus_one * N) * C := by
  have h_trans_2 : Metric.closedBall (0 : ℂ) 1 \ toMeasurable volume T ⊆ Metric.closedBall 0 1 :=
    Set.sdiff_subset
  have h_eval_eq_17 : 2 ≤ volume (Metric.closedBall (0 : ℂ) 1 \ toMeasurable volume T) := by
    have h1 : volume (Metric.closedBall (0 : ℂ) 1) - volume (toMeasurable volume T) ≤
        volume (Metric.closedBall (0 : ℂ) 1 \ toMeasurable volume T) := le_measure_sdiff
    have h2 : volume (toMeasurable volume T) = volume T := measure_toMeasurable T
    have h3 : (3 : ENNReal) ≤ volume (Metric.closedBall (0 : ℂ) 1) := by
      rw [Complex.volume_closedBall]
      have h_g3_fixed : (3 : NNReal) ≤ NNReal.pi := by
        rw [← NNReal.coe_le_coe, NNReal.coe_real_pi]
        have := Real.pi_gt_three
        push_cast
        linarith
      simpa using (ENNReal.coe_le_coe.2 h_g3_fixed)
    have kernel_nonzero : volume (toMeasurable volume T) ≠ ⊤ := by
      rw [h2]; exact (hT.trans_lt ENNReal.one_lt_top).ne
    have bound_add_diophantine_approximation_bounds_7 : volume (toMeasurable volume T) + 2 ≤ volume (Metric.closedBall (0 : ℂ) 1) := by
      calc volume (toMeasurable volume T) + 2 ≤ 1 + 2 := by rw [h2]; gcongr
        _ = 3 := by norm_num
        _ ≤ _ := h3
    exact (ENNReal.le_sub_of_add_le_left kernel_nonzero bound_add_diophantine_approximation_bounds_7).trans h1
  refine polynomial_bound_on_large_measure_set q _ C N hq h_trans_2 h_eval_eq_17 (fun w hw => ?_) z hz
  obtain ⟨hw1, exists_lift_with_decomposition⟩ := (Set.mem_sdiff w).1 hw
  exact hC w (by simpa using hw1) fun h => exists_lift_with_decomposition (subset_toMeasurable _ _ h)

theorem multivariate_polynomial_bound_patching_and_fixed_points (e : ℕ) : ∀ (p : MvPolynomial (Fin e) ℂ) (S : Set (Fin e → ℂ)) (C : ℝ) (N : ℕ),
    p.totalDegree ≤ N → 2 * volume S ≤ 1 →
    (∀ x : Fin e → ℂ, ‖x‖ ≤ 1 → x ∉ S → ‖eval x p‖ ≤ C) →
    ∀ x : Fin e → ℂ, ‖x‖ ≤ 1 → ‖eval x p‖ ≤ Real.exp ((e : ℝ) * log12_plus_one * N) * C := by
  induction e with
  | zero =>
    intro p S C N _ hS hC x hx
    have hxS : x ∉ S := by
      intro hxS
      have cover_by_balls : S = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hxS
      have hpi : (Set.univ : Set (Fin 0 → ℂ)) = Set.pi Set.univ (fun _ => Set.univ) :=
        (Set.pi_univ _).symm
      have boolean_component_weight : volume (Set.univ : Set (Fin 0 → ℂ)) = 1 := by
        rw [hpi, volume_pi_pi]; simp
      rw [cover_by_balls, boolean_component_weight, mul_one] at hS
      exact absurd hS (by norm_num)
    simpa using hC x hx hxS
  | succ n ih =>
    intro p S C N hN hS hC x hx
    classical
    have hφ := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
    have hcons : ∀ w : ℂ × (Fin n → ℂ),
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm w = Fin.cons w.1 w.2 := by
      intro w
      simp [MeasurableEquiv.piFinSuccAbove]
      try rfl
    set S₁ : Set (ℂ × (Fin n → ℂ)) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm ⁻¹' toMeasurable volume S
      with hS₁
    have special_j_finite_set : MeasurableSet S₁ :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm.measurable
        (measurableSet_toMeasurable _ _)
    have h_vol_eq : volume S₁ = volume S := by
      rw [hS₁, (MeasurePreserving.symm _ hφ).measure_preimage_equiv]
      exact measure_toMeasurable S
    have hf : Measurable fun x' : Fin n → ℂ => volume ((fun y : ℂ => (y, x')) ⁻¹' S₁) :=
      measurable_measure_prodMk_right special_j_finite_set
    have hint : ∫⁻ x' : Fin n → ℂ, volume ((fun y : ℂ => (y, x')) ⁻¹' S₁) = volume S := by
      rw [← Measure.prod_apply_symm special_j_finite_set, ← Measure.volume_eq_prod]; exact h_vol_eq
    set S' : Set (Fin n → ℂ) := {x' | 1 < volume ((fun y : ℂ => (y, x')) ⁻¹' S₁)} with filtered_set
    have hS' : 2 * volume S' ≤ 1 := by
      have hm := mul_meas_ge_le_lintegral₀ (μ := volume) hf.aemeasurable 1
      rw [one_mul, hint] at hm
      calc 2 * volume S' ≤ 2 * volume {x' : Fin n → ℂ | 1 ≤ volume ((fun y : ℂ => (y, x')) ⁻¹' S₁)} :=
            mul_le_mul_of_nonneg_left (measure_mono fun x' hx' =>
              show 1 ≤ volume ((fun y : ℂ => (y, x')) ⁻¹' S₁) from
                le_of_lt (show 1 < volume ((fun y : ℂ => (y, x')) ⁻¹' S₁) from hx')) (zero_le)
        _ ≤ 2 * volume S := mul_le_mul_of_nonneg_left hm (zero_le)
        _ ≤ 1 := hS
    have total_coeff_degree : ∀ x' : Fin n → ℂ,
        (Polynomial.map (eval x') (finSuccEquiv ℂ n p)).natDegree ≤ N := fun x' =>
      Polynomial.natDegree_map_le.trans
        ((natDegree_finSuccEquiv p).le.trans ((degreeOf_le_totalDegree p 0).trans hN))
    have hnorm : ∀ (y : ℂ) (x' : Fin n → ℂ), ‖y‖ ≤ 1 → ‖x'‖ ≤ 1 →
        ‖(Fin.cons y x' : Fin (n + 1) → ℂ)‖ ≤ 1 := by
      intro y x' hy hx'
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hy
      · simpa using (norm_le_pi_norm x' j).trans hx'
    have cone_satisfaction : ∀ x' : Fin n → ℂ, ‖x'‖ ≤ 1 → x' ∉ S' → ∀ y : ℂ, ‖y‖ ≤ 1 →
        ‖eval (Fin.cons y x' : Fin (n + 1) → ℂ) p‖ ≤ Real.exp (log12_plus_one * N) * C := by
      intro x' hx' x_prime_in_s_or_one y hy
      rw [eval_eq_eval_mv_eval']
      have hT : volume ((fun y : ℂ => (y, x')) ⁻¹' S₁) ≤ 1 := not_lt.1 x_prime_in_s_or_one
      refine polynomial_bound_outside_small_set _ ((fun y : ℂ => (y, x')) ⁻¹' S₁) C N (total_coeff_degree x') hT ?_ y hy
      intro z hz hypothesis_z
      rw [← eval_eq_eval_mv_eval']
      refine hC _ (hnorm z x' hz hx') ?_
      intro hmem
      apply hypothesis_z
      show (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm (z, x') ∈
        toMeasurable volume S
      rw [hcons]
      exact subset_toMeasurable _ _ hmem
    have zero_character_bounded_denominator : ∀ x' : Fin n → ℂ,
        eval x' (Polynomial.eval (MvPolynomial.C (x 0)) (finSuccEquiv ℂ n p)) =
          eval (Fin.cons (x 0) x' : Fin (n + 1) → ℂ) p := by
      intro x'
      have h1 := Polynomial.eval₂_at_apply (p := finSuccEquiv ℂ n p) (eval x') (MvPolynomial.C (x 0))
      rw [eval_C] at h1
      rw [eval_eq_eval_mv_eval', Polynomial.eval_map, h1]
    have h_total_degree_bound : (Polynomial.eval (MvPolynomial.C (x 0)) (finSuccEquiv ℂ n p)).totalDegree ≤ N := by
      rw [Polynomial.eval_eq_sum_range]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [← C_pow, totalDegree_C, add_zero]
      by_cases hc : (finSuccEquiv ℂ n p).coeff i = 0
      · rw [hc, totalDegree_zero]; exact Nat.zero_le _
      · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le p i hc).trans hN)
    have hy0 : ‖x 0‖ ≤ 1 := (norm_le_pi_norm x 0).trans hx
    have hx0 : ‖Fin.tail x‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      exact (norm_le_pi_norm x j.succ).trans hx
    have h1 := ih _ S' (Real.exp (log12_plus_one * N) * C) N h_total_degree_bound hS'
      (fun x' hx' x_prime_in_s_or_one => by rw [zero_character_bounded_denominator]; exact cone_satisfaction x' hx' x_prime_in_s_or_one (x 0) hy0) (Fin.tail x) hx0
    rw [zero_character_bounded_denominator, Fin.cons_self_tail] at h1
    calc ‖eval x p‖ ≤ Real.exp ((n : ℝ) * log12_plus_one * N) * (Real.exp (log12_plus_one * N) * C) := h1
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * log12_plus_one * N) * C := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring

theorem polynomial_norm_bound_instance : polynomial_norm_bound_patching_and_fixed_points := by
  intro e
  refine ⟨(e : ℝ) * log12_plus_one, ?_⟩
  intro p S C hS hC x hx
  exact multivariate_polynomial_bound_patching_and_fixed_points e p S C p.totalDegree le_rfl hS hC x hx

end almost_complex_lattice_automorphic.W
