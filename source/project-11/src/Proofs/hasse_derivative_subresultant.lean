import Proofs.root_valuation_hensel

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
open Polynomial witt_vector_height_assembly.hensel_lift_transcendence

namespace hasse_deriv_valuation_lemmas

section Values
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem unit_value_at_coprime (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : ¬ q ∣ m) : w (m : L) = 1 := by
  have hint : ∀ k : ℤ, w (k : L) ≤ 1 := fun k =>
    hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)
  refine le_antisymm (hw.apply_natCast_le_one (by simp) (by simp)) (le_of_not_gt fun hlt => ?_)
  have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hm).symm
  have hb := Nat.gcd_eq_gcd_ab m q
  rw [Nat.Coprime.gcd_eq_one hcop] at hb
  have h1 : (1 : L) = (m : L) * (m.gcdA q : L) + (q : L) * (m.gcdB q : L) := by
    have h := congrArg (Int.cast : ℤ → L) hb
    push_cast at h
    exact h
  have integral_valued_implies_bounded_denominator : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  have hmax := hw ((m : L) * (m.gcdA q : L)) ((q : L) * (m.gcdB q : L))
  rw [← h1, map_one, map_mul, map_mul, hwq] at hmax
  have ha : w (m : L) * w (m.gcdA q : L) < 1 :=
    calc _ ≤ w (m : L) * 1 := mul_le_mul_of_nonneg_left (hint _) (w.nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  have hb' : (q : ℝ)⁻¹ * w (m.gcdB q : L) < 1 :=
    calc _ ≤ (q : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hint _) (by positivity)
      _ < 1 := by rw [mul_one]; exact integral_valued_implies_bounded_denominator
  exact absurd hmax (not_le.mpr (max_lt ha hb'))

theorem padic_norm_pow_le_one [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹)
    {r : ℚ} (hr : ¬ q ∣ r.den) : w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀, unit_value_at_coprime w hw hq hwq hr, div_one]
  exact hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

theorem nonarch_val_factorial_hasse_derivative_subresultant (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {m : ℕ}
    (hm : m < q) : w (m.factorial : L) = 1 :=
  unit_value_at_coprime w hw hq hwq fun h => absurd (hq.dvd_factorial.mp h) (by omega)

end Values

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem coeff_in_subresultant_set {n k : ℕ} (g : R[X]) (hk : k ≤ n) : g.coeff k ∈ hensel_lift_transcendence.hasse_derivative_list (n + 1) g :=
    by
  rw [hensel_lift_transcendence.hasse_derivative_list]
  exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩))

theorem subresultant_step_from_derivative {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ hensel_lift_transcendence.hasse_derivative_list n (normalized_derivative_hensel_lift_main_2 n g)) :
    s ∈ hensel_lift_transcendence.hasse_derivative_list (n + 1) g := by
  rw [hensel_lift_transcendence.hasse_derivative_list]
  exact List.mem_append_left _ (List.mem_append_right _ hs)

theorem subring_membership_truncated {n k : ℕ} {g : R[X]} (hk : k ≤ n) {s : R}
    (hs : s ∈ hensel_lift_transcendence.hasse_derivative_list n (hasse_charpoly n k g)) : s ∈ hensel_lift_transcendence.hasse_derivative_list (n + 1) g := by
  rw [hensel_lift_transcendence.hasse_derivative_list]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hs⟩)

theorem aux_poly_monic_degree [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (normalized_derivative_hensel_lift_main_2 n g).Monic ∧ (normalized_derivative_hensel_lift_main_2 n g).natDegree = n := by
  have hcoeff : ∀ m, (normalized_derivative_hensel_lift_main_2 n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * (m + 1)) := fun m => by
    rw [normalized_derivative_hensel_lift_main_2, coeff_smul, coeff_derivative]
  have htop : (normalized_derivative_hensel_lift_main_2 n g).coeff n = 1 := by
    rw [hcoeff, ← hd, hg.coeff_natDegree, one_mul, Algebra.smul_def,
      show ((n : R) + 1) = algebraMap ℚ R (n + 1) by
        simp, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (normalized_derivative_hensel_lift_main_2 n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [hcoeff, coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
        zero_mul, smul_zero]
  have total_coeff_degree : (normalized_derivative_hensel_lift_main_2 n g).natDegree = n :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, total_coeff_degree, htop], total_coeff_degree⟩

theorem scaled_poly_monic_degree [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (hasse_charpoly n k g).Monic ∧ (hasse_charpoly n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [hasse_charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end Symbols

section Hasse
variable {R : Type} [CommRing R]

theorem hasse_deriv_monic {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  ext m
  rw [hasseDeriv_coeff, coeff_one]
  rcases m with _ | m
  · simp [← hd, hg.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem hasse_deriv_eval_zero_is_coeff (k : ℕ) (g : R[X]) : (hasseDeriv k g).eval 0 = g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
  simp

end Hasse

section loc_degree15_nonvanishing_on_complement
variable {L : Type} [Field L] (w : AbsoluteValue L ℝ) {q : ℕ}

theorem valuation_product_lt_one_hasse_deriv_valuation_lemmas {u v : L} (hu : w u ≤ 1) (boolean_component_weight : w v < 1) : w (u * v) < 1 := by
  rw [map_mul]
  calc w u * w v ≤ 1 * w v := mul_le_mul_of_nonneg_right hu (w.nonneg _)
    _ < 1 := by rw [one_mul]; exact boolean_component_weight

theorem derivative_eval_one_sum_hasse_derivative_coefficients {G : L[X]} {N : ℕ} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ i ∈ Finset.range (N + 1), (i : L) * G.coeff i := by
  rw [derivative_eval, sum_over_range' G (fun _ => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun i _ => by simp only [one_pow, mul_one]; ring

theorem p_adic_approximation_sum_hasse_derivative_subresultant [CharZero L] (hw : IsNonarchimedean w) (hq : q.Prime)
    (hwq : w (q : L) = (q : ℝ)⁻¹) {ρ : L}
    (hρ : w ρ ≤ 1) {a₀ y₀ a₁ y₁ : L} {idempotent_commutes_with_a f : ℚ} (h_remainder_4 : ¬ q ∣ idempotent_commutes_with_a.den) (hf : ¬ q ∣ f.den)
    (hyx : w y₀ ≤ w (a₀ + y₀)) (ha : w a₀ = (q : ℝ) ^ (-(idempotent_commutes_with_a : ℝ)))
    (hy : w y₀ = (q : ℝ) ^ (-(f : ℝ)))
    (h_val_lt_one : w (a₁ / a₀ - ρ * idempotent_commutes_with_a) < 1) (h_im_le_flatness : w (y₁ / y₀ - ρ * f) < 1) :
    ∃ e : ℚ, ¬ q ∣ e.den ∧ w (a₀ + y₀) = (q : ℝ) ^ (-(e : ℝ)) ∧
        w ((a₁ + y₁) / (a₀ + y₀) - ρ * e) < 1 := by
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have integral_valued_implies_bounded_denominator : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have ha0 : a₀ ≠ 0 := fun h => by
    rw [h, map_zero] at ha; exact (Real.rpow_pos_of_pos zero_character_bounded_denominator _).ne' ha.symm
  have hy0 : y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hy; exact (Real.rpow_pos_of_pos zero_character_bounded_denominator _).ne' hy.symm
  have hx0 : a₀ + y₀ ≠ 0 := fun h => by
    rw [h, map_zero] at hyx; exact (w.pos hy0).not_ge hyx
  have hax : w a₀ ≤ w (a₀ + y₀) := by
    have h := hw (a₀ + y₀) (-y₀)
    rw [add_neg_cancel_right, w.map_neg] at h
    exact h.trans (max_le le_rfl hyx)
  have key : ∀ e : L, (a₁ + y₁) / (a₀ + y₀) - ρ * e =
      a₀ / (a₀ + y₀) * (a₁ / a₀ - ρ * idempotent_commutes_with_a) + y₀ / (a₀ + y₀) * (y₁ / y₀ - ρ * f) +
        ρ * (a₀ / (a₀ + y₀) * (idempotent_commutes_with_a - e) + y₀ / (a₀ + y₀) * (f - e)) := by
    intro e
    field_simp
    ring
  have hu : w (a₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hax (w.nonneg _)
  have boolean_component_weight : w (y₀ / (a₀ + y₀)) ≤ 1 := by rw [map_div₀]; exact div_le_one_of_le₀ hyx (w.nonneg _)
  have hdiff : ∀ r s : ℚ, ¬ q ∣ r.den → ¬ q ∣ s.den → w ((r : L) - s) ≤ 1 := fun r s hr hs => by
    rw [sub_eq_add_neg]
    exact (hw _ _).trans (max_le (padic_norm_pow_le_one w hw hq hwq hr)
        (by rw [w.map_neg]; exact padic_norm_pow_le_one w hw hq hwq hs))
  have three : ∀ s t u : L, w s < 1 → w t < 1 → w u < 1 → w (s + t + u) < 1 := fun s t u hs ht hu =>
    (hw _ _).trans_lt (max_lt ((hw _ _).trans_lt (max_lt hs ht)) hu)
  rcases hax.lt_or_eq with hlt | heq
  · have second_component : w y₀ = w (a₀ + y₀) := le_antisymm hyx (by
      rcases le_max_iff.mp (hw a₀ y₀) with h | h
      exacts [absurd h hlt.not_ge, h])
    have hu' : w (a₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hlt
    refine ⟨f, hf, by rw [← second_component]; exact hy, ?_⟩
    rw [key, sub_self, mul_zero, add_zero]
    refine three _ _ _ (valuation_product_lt_one_hasse_deriv_valuation_lemmas w hu h_val_lt_one) (valuation_product_lt_one_hasse_deriv_valuation_lemmas w boolean_component_weight h_im_le_flatness) (valuation_product_lt_one_hasse_deriv_valuation_lemmas w hρ ?_)
    rw [mul_comm]
    exact valuation_product_lt_one_hasse_deriv_valuation_lemmas w (hdiff idempotent_commutes_with_a f h_remainder_4 hf) hu'
  · refine ⟨idempotent_commutes_with_a, h_remainder_4, by rw [← heq]; exact ha, ?_⟩
    rw [key, sub_self, mul_zero, zero_add]
    refine three _ _ _ (valuation_product_lt_one_hasse_deriv_valuation_lemmas w hu h_val_lt_one) (valuation_product_lt_one_hasse_deriv_valuation_lemmas w boolean_component_weight h_im_le_flatness) (valuation_product_lt_one_hasse_deriv_valuation_lemmas w hρ ?_)
    rcases hyx.lt_or_eq with hylt | second_component
    · have hv' : w (y₀ / (a₀ + y₀)) < 1 := by rw [map_div₀]; exact (div_lt_one (w.pos hx0)).mpr hylt
      rw [mul_comm]
      exact valuation_product_lt_one_hasse_deriv_valuation_lemmas w (hdiff f idempotent_commutes_with_a hf h_remainder_4) hv'
    · have hfe : (q : ℝ) ^ (-(f : ℝ)) = (q : ℝ) ^ (-(idempotent_commutes_with_a : ℝ)) := by rw [← hy, ← ha, second_component, heq]
      have h := congrArg (Real.logb q) hfe
      rw [Real.logb_rpow zero_character_bounded_denominator integral_valued_implies_bounded_denominator.ne', Real.logb_rpow zero_character_bounded_denominator integral_valued_implies_bounded_denominator.ne', neg_inj] at h
      have h' : f = idempotent_commutes_with_a := by exact_mod_cast h
      rw [h', sub_self, mul_zero, map_zero]
      exact one_pos

end loc_degree15_nonvanishing_on_complement

end hasse_deriv_valuation_lemmas

open hasse_deriv_valuation_lemmas in
theorem trivial_hypothesis_placeholder : hasse_deriv_valuation_lemmas := by
  intro hB hU hT hN hP h2 left_kernel_of_one_minus_eps L _ _ _ w q n ρ hq hnq hw hwq hρ ih g hg hd quadratic_form_bound_by_rank eval2_homogeneous_scaling_compatible_embedding_lifting x hx hx0
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ s ∈ hensel_lift_transcendence.hasse_derivative_list (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 :=
      fun s hs => (quadratic_form_bound_by_rank s hs).1
  obtain ⟨a, ha, hy, hyx, hyb, hcz, h_s_c_ne_zero⟩ := hP L w n g x hg hd log_height_upper_bound_height_bounds_and_monotonicity hx
  have integrality_from_condition := aux_poly_monic_degree hg hd
  have hA : a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 a) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (power_series_log_derivative_at_zero a - ρ * e) < 1 := fun ha0 =>
    ih _ integrality_from_condition.1 integrality_from_condition.2 (fun s hs => quadratic_form_bound_by_rank s (subresultant_step_from_derivative hs))
      (fun s hs => eval2_homogeneous_scaling_compatible_embedding_lifting s (subresultant_step_from_derivative hs)) a (ha.resolve_left ha0) ha0
  have hC : ∀ k ≤ n + 1, (hasseDeriv k g).eval a ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (power_series_log_derivative_at_zero ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k hk hc0
    rcases hk.lt_or_eq with hk | rfl
    · by_cases ha0 : a = 0
      · rw [ha0, hasse_deriv_eval_zero_is_coeff] at hc0 ⊢
        obtain ⟨e, he1, e2_intertwining⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting _ (coeff_in_subresultant_set g (by omega)) hc0
        refine ⟨e, by simpa using hq.ne_one, ?_, by simpa using e2_intertwining⟩
        rw [he1, ← Real.rpow_intCast]
        push_cast
        rfl
      · have unitary_inverse_product := scaled_poly_monic_degree n k g
        exact ih _ unitary_inverse_product.1 unitary_inverse_product.2 (fun s hs => quadratic_form_bound_by_rank s (subring_membership_truncated (by omega) hs))
          (fun s hs => eval2_homogeneous_scaling_compatible_embedding_lifting s (subring_membership_truncated (by omega) hs)) _
              (h_s_c_ne_zero ha0 k (by omega)) hc0
    · refine ⟨0, by simpa using hq.ne_one, ?_, ?_⟩ <;> simp [hasse_deriv_monic hg hd, power_series_log_derivative_at_zero]
  rcases hy with hy0 | hy1
  · rw [sub_eq_zero.mp hy0] at hx0 ⊢
    exact hA hx0
  set y := x - a with h_y_def_2
  have x_eq_a_add_y : x = a + y := by rw [h_y_def_2]; ring
  obtain ⟨hsum, h_sum_eq_4⟩ := hT L g a y (by rw [← x_eq_a_add_y]; exact hx) hy1 hcz
  rw [hd] at hsum h_sum_eq_4
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ (p : (PowerSeries L)[X]) (b : PowerSeries L),
      (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 b) =
          PowerSeries.coeff 0 (p.eval b) := by
    intro p b
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map, eval₂_at_apply]
  have hy₀ : PowerSeries.coeff 0 y = PowerSeries.coeff 0 x - PowerSeries.coeff 0 a := map_sub _ _ _
  obtain ⟨wronskian_valuation_bounds_2, h_log_height_bound_6, hgx, h_integrable_3, h_continuous_on_2⟩ := hN L w (g.map PowerSeries.constantCoeff)
      (PowerSeries.coeff 0 x)
    (PowerSeries.coeff 0 a) (by rw [homogeneous_form_eval_diophantine_approximation_main_2, hx, map_zero]) (fun h => hy1 (by rw [hy₀, h, sub_self]))
    (fun b hb => by rw [← hy₀]; exact hyb b hb)
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) with hG
  have find_spec_prop : G.natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (g.map PowerSeries.constantCoeff).natDegree ≤ n + 1 := natDegree_map_le.trans hd.le
    have h2 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    simpa using Nat.mul_le_mul h1 h2
  have h_coeff_deriv : ∀ k, G.coeff k = PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k := by
    intro k
    rw [h_continuous_on_2 k, hasseDeriv_map, homogeneous_form_eval_diophantine_approximation_main_2, hy₀]
  have hG' : (derivative G).eval 1 = ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i) := by
    rw [derivative_eval_one_sum_hasse_derivative_coefficients find_spec_prop]
    simp_rw [h_coeff_deriv]
  have h_sum_range : ∑ i ∈ Finset.range (n + 1 + 1),
      (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0
          y ^ i) ≠ 0 := by
    rw [← hG', h_log_height_bound_6]
    exact mul_ne_zero (fun h => hy1 (by rw [hy₀, h])) hgx
  have coeff_bound : ∀ k ≤ n + 1, w (PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) ≤ w (∑ i ∈ Finset.range (n + 1 + 1),
        (i : L) * (PowerSeries.coeff 0 ((hasseDeriv i g).eval a) * PowerSeries.coeff 0 y ^ i)) := by
    intro k _
    have h := (hB L w G (n + 1) k find_spec_prop wronskian_valuation_bounds_2 h_integrable_3).2 hw
    rwa [nonarch_val_factorial_hasse_derivative_subresultant w hw hq hwq hnq, inv_one, one_mul, h_coeff_deriv, hG'] at h
  have hE : ∀ k, ∃ e : ℚ, k ≤ n + 1 → PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0 →
      ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) = (q : ℝ) ^ (-(e : ℝ)) ∧
      w (power_series_log_derivative_at_zero ((hasseDeriv k g).eval a) - ρ * e) < 1 := by
    intro k
    by_cases h : k ≤ n + 1 ∧ PowerSeries.coeff 0 ((hasseDeriv k g).eval a) ≠ 0
    · obtain ⟨e, he⟩ := hC k h.1 (fun h0 => h.2 (by rw [h0, map_zero]))
      exact ⟨e, fun _ _ => he⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose e he using hE
  have htop : PowerSeries.coeff 0 ((hasseDeriv (n + 1) g).eval a) = 1 := by
    simp [hasse_deriv_monic hg hd]
  obtain ⟨f, hf1, hf2⟩ := h2 L w q (n + 1)
      (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a)) e
    (PowerSeries.coeff 0 y) hq hnq hw hy1 (by rw [htop]; exact one_ne_zero) hsum
    (fun k hk transition_matrix_existence => ⟨(he k hk transition_matrix_existence).1, (he k hk transition_matrix_existence).2.1⟩)
  have h_coeff_nonzero_implies : ∀ k ≤ n + 1, PowerSeries.coeff 0
      ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k ≠ 0 → ¬ q ∣ (e k).den ∧
        w (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k) =
            (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
                w (power_series_log_derivative_at_zero ((hasseDeriv k g).eval a) - ρ * (e k : L)) < 1 := by
    intro k hk norm_nonneg_z
    obtain ⟨h1, h2, h3⟩ := he k hk (left_ne_zero_of_mul norm_nonneg_z)
    refine ⟨h1, ?_, h3⟩
    rw [map_mul, map_pow, h2, hf2, ← Real.rpow_natCast, ← Real.rpow_mul zero_character_bounded_denominator.le, ← Real.rpow_add zero_character_bounded_denominator]
    congr 1
    push_cast
    ring
  have h_im_le_flatness := left_kernel_of_one_minus_eps L w q (n + 1) ρ (power_series_log_derivative_at_zero y)
    (fun k => PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)
    (fun k => power_series_log_derivative_at_zero ((hasseDeriv k g).eval a)) e f hq hw hwq hρ hf1 hsum h_sum_range coeff_bound h_coeff_nonzero_implies h_sum_eq_4
  by_cases ha0 : a = 0
  · rw [x_eq_a_add_y, ha0, zero_add]
    exact ⟨f, hf1, hf2, h_im_le_flatness⟩
  obtain ⟨idempotent_commutes_with_a, h_idempotent_2, h_idempotent_prop, idempotent_property⟩ := hA ha0
  have hyx' : w (PowerSeries.coeff 0 y) ≤ w (PowerSeries.coeff 0 a + PowerSeries.coeff 0 y) := by
    rw [← map_add, ← x_eq_a_add_y]; exact hyx
  obtain ⟨ex, h1, h2, h3⟩ := p_adic_approximation_sum_hasse_derivative_subresultant w hw hq hwq hρ (a₁ := PowerSeries.coeff 1 a)
    (y₁ := PowerSeries.coeff 1 y) h_idempotent_2 hf1 hyx' h_idempotent_prop hf2 idempotent_property h_im_le_flatness
  refine ⟨ex, h1, by rw [x_eq_a_add_y, map_add]; exact h2, ?_⟩
  rw [power_series_log_derivative_at_zero, x_eq_a_add_y, map_add, map_add]
  exact h3

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.schanuel_height_assembly
