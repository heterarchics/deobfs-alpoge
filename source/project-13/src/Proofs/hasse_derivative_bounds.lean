import Proofs.poly_derivative_roots

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
namespace hasse_deriv_coeff_bounds
open Polynomial bounded_height_framework.One

variable {L : Type} [Field L] [CharZero L]

theorem monic_poly_coeff_vanishing {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hm : P.natDegree = m)
    (hs : ∀ s ∈ hasse_derivative_list m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ)
    (hk : PowerSeries.coeff 0 (P.coeff k) = 0) : P.coeff k = 0 := by
  rcases lt_trichotomy k m with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    apply hs _ _ hk
    simp only [hasse_derivative_list, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, h, rfl⟩)
  · rw [← hm, hP.coeff_natDegree] at hk
    simp at hk
  · exact coeff_eq_zero_of_natDegree_lt (hm ▸ h)

theorem aux_poly_monic_degree {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (normalized_derivative_hensel_lift_main_2 n g).Monic ∧ (normalized_derivative_hensel_lift_main_2 n g).natDegree = n := by
  have hle : (normalized_derivative_hensel_lift_main_2 n g).natDegree ≤ n := by
    unfold normalized_derivative_hensel_lift_main_2
    refine (natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans ?_)
    omega
  have hc : (normalized_derivative_hensel_lift_main_2 n g).coeff n = 1 := by
    have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
    simp only [normalized_derivative_hensel_lift_main_2, coeff_smul, coeff_derivative, h1, one_mul]
    rw [show ((n : PowerSeries L) + 1) =
        algebraMap ℚ (PowerSeries L) (n + 1) by simp, Algebra.smul_def,
      ← map_mul, inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), map_one]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hc, le_antisymm hle ?_⟩
  exact le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)

theorem scaled_poly_monic_degree (n k : ℕ) (g : (PowerSeries L)[X]) :
    (hasse_charpoly n k g).Monic ∧ (hasse_charpoly n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [hasse_charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem subset_relations {n : ℕ} {g : (PowerSeries L)[X]} {s : PowerSeries L} :
    (s ∈ hasse_derivative_list n (normalized_derivative_hensel_lift_main_2 n g) → s ∈ hasse_derivative_list (n + 1) g) ∧
    (∀ k ≤ n, s ∈ hasse_derivative_list n (hasse_charpoly n k g) → s ∈ hasse_derivative_list (n + 1) g) ∧
    (∀ k ≤ n, s = g.coeff k → s ∈ hasse_derivative_list (n + 1) g) := by
  simp only [hasse_derivative_list, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun h => Or.inl (Or.inr h), fun k hk h => Or.inr ⟨k, by omega, h⟩,
    fun k hk h => Or.inl (Or.inl ⟨k, by omega, h.symm⟩)⟩

omit [CharZero L] in
theorem hasse_deriv_monic {n : ℕ} {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    hasseDeriv (n + 1) g = 1 := by
  have h0 : (hasseDeriv (n + 1) g).natDegree = 0 := by
    have := natDegree_hasseDeriv_le g (n + 1)
    omega
  have h1 : g.coeff (n + 1) = 1 := by rw [← hd]; exact hg.coeff_natDegree
  rw [eq_C_of_natDegree_eq_zero h0, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one,
      one_mul, h1, C_1]

omit [CharZero L] in
theorem hasse_deriv_eval_zero_is_coeff (k : ℕ) (g : (PowerSeries L)[X]) : (hasseDeriv k g).eval 0 =
    g.coeff k := by
  rw [← coeff_zero_eq_eval_zero, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

omit [CharZero L] in
theorem eval_constant_coeff_commutes (p : (PowerSeries L)[X]) (a : PowerSeries L) :
    PowerSeries.coeff 0 (p.eval a) = (p.map PowerSeries.constantCoeff).eval
        (PowerSeries.coeff 0 a) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_hom]

omit [CharZero L] in
theorem derivative_eval_one_formula {N : ℕ} {G : L[X]} (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  have hlt : (derivative G).natDegree < N + 1 := by
    have := natDegree_derivative_le G
    omega
  rw [eval_eq_sum_range' hlt, Finset.sum_range_succ' (fun k => (k : L) * G.coeff k),
      Finset.sum_range_succ,
    coeff_derivative, coeff_eq_zero_of_natDegree_lt (show G.natDegree < N + 1 by omega)]
  simp only [one_pow, mul_one, zero_mul, add_zero, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

omit [CharZero L] in
theorem coeff_zero_times {s : PowerSeries L} (hs : s = 0 ∨ PowerSeries.coeff 0 s ≠ 0) :
    PowerSeries.coeff 0 s * power_series_log_derivative_at_zero s = PowerSeries.coeff 1 s := by
  rcases hs with rfl | hs
  · simp [power_series_log_derivative_at_zero]
  · rw [power_series_log_derivative_at_zero]
    field_simp

theorem lower_bound_G_prime_log_height_bounds_2 {n d : ℕ} {M : ℝ} (hnd : n + 1 ≤ d) (hM : 1 ≤ M) :
    2 + (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ 4 * d * 4 ^ d * M := by
  have h4 : (4 : ℝ) ^ (n + 1) ≤ 4 ^ d := pow_le_pow_right₀ (by norm_num) hnd
  have h_not_diff : (n : ℝ) + 1 ≤ d := by exact_mod_cast hnd
  have moller_column_decomposition : (1 : ℝ) ≤ d := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have four_le_pow_d : (4 : ℝ) ≤ 4 ^ d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 1 ≤ d)
  have hP : (4 : ℝ) ≤ 4 ^ d * M := by nlinarith
  have h1 : (n + 2 : ℝ) * 4 ^ (n + 1) ≤ (d + 1) * 4 ^ d :=
    mul_le_mul (by linarith) h4 (by positivity) (by positivity)
  have h2 : (n + 2 : ℝ) * 4 ^ (n + 1) * M ≤ (d + 1) * (4 ^ d * M) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 moller_column_decomposition) (by positivity : (0 : ℝ) ≤ 4 ^ d * M)]

end hasse_deriv_coeff_bounds

open Polynomial bounded_height_framework.One hasse_deriv_coeff_bounds in
theorem main_theorem_hypotheses_set_a_nonarchimedean_height_main : hasse_deriv_coeff_bounds := by
  intro hCB h_subset_closure h_bilinear_action h_n_ne_zero_2 h_intro_2 adjoin_le_sup L _ _ _ w d n hnd ih g hg total_coeff_degree hsym x hx hx0
  set M := max 1 (w (d.factorial : L))⁻¹ with matrix_def_proof
  set c := 4 * (d : ℝ) * 4 ^ d * M with h_c_def_4
  set B := c ^ n with b_def
  have hM : 1 ≤ M := le_max_left _ _
  have moller_column_decomposition : (1 : ℝ) ≤ 4 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le moller_column_decomposition
        (one_le_pow₀ (by norm_num))) hM
  have hB : 1 ≤ B := one_le_pow₀ hc
  have h_good_poly_cond : good_polynomial_condition_nonarchimedean_height_main w n (normalized_derivative_hensel_lift_main_2 n g) := by
    intro s hs
    exact hsym s (subset_relations.1 hs)
  have h_good_poly_condition : ∀ k ≤ n, good_polynomial_condition_nonarchimedean_height_main w n (hasse_charpoly n k g) := by
    intro k hk s hs
    exact hsym s (subset_relations.2.1 k hk hs)
  have h_coeff_bound_3 : ∀ k ≤ n, w (power_series_log_derivative_at_zero (g.coeff k)) ≤ 1 :=
      fun k hk => (hsym _ (subset_relations.2.2 k hk rfl)).2
  obtain ⟨h_sum_le_height, h_norm_bound_4⟩ := aux_poly_monic_degree hg total_coeff_degree
  have hxu : PowerSeries.coeff 0 x ≠ 0 :=
    h_subset_closure L g x hg (monic_poly_coeff_vanishing hg total_coeff_degree fun s hs => (hsym s hs).1) hx hx0
  obtain ⟨a, ha, hy, hyx, hyb, hc0, h_s_c_ne_zero⟩ := h_intro_2 L w n g x hg total_coeff_degree (fun s hs => (hsym s hs).1) hx
  have h_log_nonneg_6 : power_series_log_derivative_at_zero (0 : PowerSeries L) = 0 := by simp [power_series_log_derivative_at_zero]
  have h_log_nonneg_3 : power_series_log_derivative_at_zero (1 : PowerSeries L) = 0 := by simp [power_series_log_derivative_at_zero]
  have term_bradfo : w (power_series_log_derivative_at_zero a) ≤ B := by
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [h_log_nonneg_6, map_zero]
      linarith
    · exact ih _ h_sum_le_height h_norm_bound_4 h_good_poly_cond a (ha.resolve_left ha0) ha0
  have hau : a = 0 ∨ PowerSeries.coeff 0 a ≠ 0 := by
    rcases eq_or_ne a 0 with h | ha0
    · exact Or.inl h
    · exact Or.inr (h_subset_closure L _ a h_sum_le_height (monic_poly_coeff_vanishing h_sum_le_height h_norm_bound_4 fun s hs => (h_good_poly_cond s hs).1)
        (ha.resolve_left ha0) ha0)
  have h_pair_elim : ∀ k < n + 1 + 1, w (power_series_log_derivative_at_zero ((hasseDeriv k g).eval a)) ≤ B := by
    intro k hk
    by_cases hz : (hasseDeriv k g).eval a = 0
    · rw [hz, h_log_nonneg_6, map_zero]
      linarith
    by_cases main_result_q_submodule_and_formal_series : k ≤ n
    · rcases eq_or_ne a 0 with rfl | ha0
      · rw [hasse_deriv_eval_zero_is_coeff]
        exact (h_coeff_bound_3 k main_result_q_submodule_and_formal_series).trans hB
      · obtain ⟨index_membership, h_finrank_bound_2⟩ := scaled_poly_monic_degree n k g
        exact ih _ index_membership h_finrank_bound_2 (h_good_poly_condition k main_result_q_submodule_and_formal_series) _ (h_s_c_ne_zero ha0 k main_result_q_submodule_and_formal_series) hz
    · obtain rfl : k = n + 1 := by omega
      rw [hasse_deriv_monic hg total_coeff_degree, eval_one, h_log_nonneg_3, map_zero]
      linarith
  rcases hy with hy0 | h_y_le_u_sq
  · obtain rfl : x = a := sub_eq_zero.1 hy0
    calc w (power_series_log_derivative_at_zero x) ≤ B := term_bradfo
      _ ≤ c * B := le_mul_of_one_le_left (by linarith) hc
      _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]
  have kernel_nonzero : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 x := by
    intro h
    apply h_y_le_u_sq
    rw [map_sub, h, sub_self]
  have hg0 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 x) = 0 := by
    rw [← eval_constant_coeff_commutes, hx, map_zero]
  have box_extension_bound : ∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 x - b) := by
    intro b hb
    rw [← map_sub]
    exact hyb b hb
  obtain ⟨wronskian_valuation_bounds_2, h_log_height_bound_6, hgd, h_continuous_on_2, h_g_le_k⟩ := h_n_ne_zero_2 L w _ _ _ hg0 kernel_nonzero box_extension_bound
  have find_spec_prop : ((g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X)).natDegree ≤ n + 1 := by
    refine natDegree_comp_le.trans ?_
    have h1 : (C (PowerSeries.coeff 0 a) + C
        (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X).natDegree ≤ 1 := by
      compute_degree
    have h2 := (natDegree_map_le (f := PowerSeries.constantCoeff) (p := g)).trans total_coeff_degree.le
    nlinarith
  generalize (g.map PowerSeries.constantCoeff).comp (C (PowerSeries.coeff 0 a) +
      C (PowerSeries.coeff 0 x - PowerSeries.coeff 0 a) * X) = G at wronskian_valuation_bounds_2 h_log_height_bound_6 h_continuous_on_2 h_g_le_k find_spec_prop
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 (x - a) ^ k =
      G.coeff k := by
    intro k
    rw [h_g_le_k k, eval_constant_coeff_commutes, ← hasseDeriv_map, map_sub]
  obtain ⟨-, iterated_tower_bounds_2⟩ := h_bilinear_action L g a (x - a) (by rw [show a + (x - a) = x by ring]; exact hx) h_y_le_u_sq hc0
  rw [total_coeff_degree] at iterated_tower_bounds_2
  simp only [hz] at iterated_tower_bounds_2
  rw [← derivative_eval_one_formula find_spec_prop] at iterated_tower_bounds_2
  have h_d_nonempty : (derivative G).eval 1 ≠ 0 := by
    rw [h_log_height_bound_6]
    exact mul_ne_zero (sub_ne_zero.2 kernel_nonzero.symm) hgd
  have approx_comap_prop : ∀ k, w (G.coeff k) ≤ 4 ^ (n + 1) * M * w ((derivative G).eval 1) := by
    intro k
    refine (hCB L w G (n + 1) k find_spec_prop wronskian_valuation_bounds_2 h_continuous_on_2).1.trans ?_
    gcongr
    exact adjoin_le_sup L w (n + 1) d hnd
  have h_im_le_flatness : w (power_series_log_derivative_at_zero (x - a)) ≤ (n + 2) * 4 ^ (n + 1) * M * B := by
    have h_witness_27 : 0 < w ((derivative G).eval 1) := w.pos h_d_nonempty
    have h1 : w ((derivative G).eval 1) * w (power_series_log_derivative_at_zero (x - a)) ≤
        ∑ k ∈ Finset.range (n + 1 + 1), 4 ^ (n + 1) * M * w ((derivative G).eval 1) * B := by
      rw [← map_mul, eq_neg_of_add_eq_zero_left iterated_tower_bounds_2, AbsoluteValue.map_neg]
      refine (AbsoluteValue.sum_le w _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [map_mul]
      exact mul_le_mul (approx_comap_prop k) (h_pair_elim k (Finset.mem_range.1 hk)) (w.nonneg _) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) h_witness_27
    push_cast
    ring
  have hsum : PowerSeries.coeff 0 x * power_series_log_derivative_at_zero x =
      PowerSeries.coeff 0 a * power_series_log_derivative_at_zero a + PowerSeries.coeff 0 (x - a) * power_series_log_derivative_at_zero (x - a) := by
    rw [coeff_zero_times (Or.inr hxu), coeff_zero_times hau,
        coeff_zero_times (Or.inr h_y_le_u_sq),
      ← map_add]
    congr 1
    ring
  have ha0 : w (PowerSeries.coeff 0 a) ≤ 2 * w (PowerSeries.coeff 0 x) := by
    have h : PowerSeries.coeff 0 a = PowerSeries.coeff 0 x + -PowerSeries.coeff 0 (x - a) := by
      rw [map_sub]
      ring
    rw [h]
    refine (w.add_le _ _).trans ?_
    rw [AbsoluteValue.map_neg]
    linarith
  have hwx : 0 < w (PowerSeries.coeff 0 x) := w.pos hxu
  have hfin : w (PowerSeries.coeff 0 x) * w (power_series_log_derivative_at_zero x) ≤
      w (PowerSeries.coeff 0 x) * ((2 + (n + 2) * 4 ^ (n + 1) * M) * B) := by
    rw [← map_mul, hsum]
    refine (w.add_le _ _).trans ?_
    rw [map_mul, map_mul]
    have e1 := mul_le_mul ha0 term_bradfo (w.nonneg _) (by positivity)
    have e2 := mul_le_mul hyx h_im_le_flatness (w.nonneg _) (w.nonneg _)
    calc _ ≤ 2 * w (PowerSeries.coeff 0 x) * B +
          w (PowerSeries.coeff 0 x) * ((n + 2) * 4 ^ (n + 1) * M * B) := add_le_add e1 e2
      _ = _ := by ring
  calc w (power_series_log_derivative_at_zero x) ≤ (2 + (n + 2) * 4 ^ (n + 1) * M) * B := le_of_mul_le_mul_left hfin hwx
    _ ≤ c * B := mul_le_mul_of_nonneg_right (lower_bound_G_prime_log_height_bounds_2 hnd hM) (by linarith)
    _ = c ^ (n + 1) := by rw [pow_succ, mul_comm]

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

private lemma nonarchimedean_int_le_one {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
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
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (nonarchimedean_int_le_one hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (nonarchimedean_int_le_one hw _)) h_q_inv_le_j
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)

private lemma nonarch_val_rat_le_one {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) :
        w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := nonarch_valuation_natural_lower_bound (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (nonarchimedean_int_le_one hw r.num).trans hden

private lemma prime_den_add {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma prime_den_mul {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma denominator_not_divisible_by_prime_sum {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine prime_den_add hq he (prime_den_mul hq ?_ hf)
  simpa using hq.one_lt.ne'

private lemma nonarchimedean_sum_lt_schanuel_height_assembly {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)

theorem opaque_valuation_linear_combination_result : valuation_linear_combination_bound_schanuel_height_assembly := by
  intro L _ _ w q N ρ j z eval2_hom_from_subring e f hq hw hwq hρ hf norm_nonneg_z hG coeff_bound null_space_span_bound_bounded_integral_element heq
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
  set t : ℕ → L := fun i => z i * (eval2_hom_from_subring i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * eval2_hom_from_subring i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1),
          z i := by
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
    refine nonarchimedean_sum_lt_schanuel_height_assembly hw ⟨0, by simp⟩ t fun i hi => ?_
    have epsilon_bound_v2 : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using norm_pos_x
    obtain ⟨explicit_5x5_matrix, tendsto_v, h_small_denom⟩ := null_space_span_bound_bounded_integral_element i epsilon_bound_v2 hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (eval2_hom_from_subring i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos h_small_denom) (coeff_bound i epsilon_bound_v2)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases boolean_component_weight : e i + i * f = μ
      · simpa [boolean_component_weight] using norm_pos_x
      have q_gt_one : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have product_lt_exp : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun h_eval_eq_9 => boolean_component_weight ?_
        rw [tendsto_v, hv₀] at h_eval_eq_9
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff q_gt_one).mp h_eval_eq_9.le)
          ((Real.rpow_le_rpow_left_iff q_gt_one).mp h_eval_eq_9.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine nonarch_val_rat_le_one hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine prime_den_add hq (denominator_not_divisible_by_prime_sum hq i explicit_5x5_matrix hf) ?_
        rw [Rat.neg_den]
        exact denominator_not_divisible_by_prime_sum hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact product_lt_exp
        _ ≤ w G := coeff_bound k₀ k0_le_degree
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right norm_pos_x).mp hlt

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

end

end
