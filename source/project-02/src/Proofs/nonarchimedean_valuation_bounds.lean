module
public import Proofs.nonarchimedean_height_roots

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

private lemma finite_place_integer_bound_valuation_bounds_and_contradictions {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

private lemma nonarch_valuation_natural_lower_bound {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have h_bezout := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at h_bezout
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) h_bezout
    push_cast at h
    exact h
  have h_q_inv_le_j : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (finite_place_integer_bound_valuation_bounds_and_contradictions hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (finite_place_integer_bound_valuation_bounds_and_contradictions hw _)) h_q_inv_le_j
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)

private lemma padic_power_le_one {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := nonarch_valuation_natural_lower_bound (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (finite_place_integer_bound_valuation_bounds_and_contradictions hw r.num).trans hden

private lemma prime_not_div_sum_den {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den) (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma prime_not_div_prod_den {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den) (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma denominator_not_divisible_by_prime_sum {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine prime_not_div_sum_den hq he (prime_not_div_prod_den hq ?_ hf)
  simpa using hq.one_lt.ne'

private lemma fin_sum_truncation {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w) {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)

theorem derivative_valuation_shift_result : derivative_valuation_shift := by
  intro L _ _ w q N ρ j z wronskian_determinant_definable_field_height_frame e f hq hw hwq hρ hf norm_nonneg_z hG coeff_bound_3 null_space_span_bound_bounded_integral_element heq
  set G := ∑ i ∈ Finset.range (N + 1), (i : L) * z i with h_zero
  have kernel_nonzero : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun k => w (z k)) kernel_nonzero
  have z_ne_zero : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have k0_le_degree : k₀ ≤ N := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := null_space_span_bound_bounded_integral_element k₀ k0_le_degree z_ne_zero
  have norm_pos_x : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (wronskian_determinant_definable_field_height_frame i - ρ * e i) + ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * wronskian_determinant_definable_field_height_frame i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1), z i := by
    rw [h_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [norm_nonneg_z, mul_zero, sub_zero] at hsum
  have v_le_bound_expr : G * (j - ρ * f) = -∑ i ∈ Finset.range (N + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [v_le_bound_expr, w.map_neg]
    refine fin_sum_truncation hw ⟨0, by simp⟩ t fun i hi => ?_
    have epsilon_bound_v2 : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using norm_pos_x
    obtain ⟨explicit_5x5_matrix, tendsto_v, h_small_denom⟩ := null_space_span_bound_bounded_integral_element i epsilon_bound_v2 hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (wronskian_determinant_definable_field_height_frame i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos h_small_denom) (coeff_bound_3 i epsilon_bound_v2)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases frame_derivative_formula : e i + i * f = μ
      · simpa [frame_derivative_formula] using norm_pos_x
      have q_gt_one : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have product_lt_exp : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun h_eval_eq_14 => frame_derivative_formula ?_
        rw [tendsto_v, hv₀] at h_eval_eq_14
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff q_gt_one).mp h_eval_eq_14.le)
          ((Real.rpow_le_rpow_left_iff q_gt_one).mp h_eval_eq_14.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine padic_power_le_one hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine prime_not_div_sum_den hq (denominator_not_divisible_by_prime_sum hq i explicit_5x5_matrix hf) ?_
        rw [Rat.neg_den]
        exact denominator_not_divisible_by_prime_sum hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact product_lt_exp
        _ ≤ w G := coeff_bound_3 k₀ k0_le_degree
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right norm_pos_x).mp hlt

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
