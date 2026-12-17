import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.power_series_coefficient_shift

variable {R : Type} [CommRing R]

private theorem product_coeff_low_order {y z : R⸨X⸩} {a b : ℤ} (hy : ∀ m < a, y.coeff m = 0)
    (hz : ∀ m < b, z.coeff m = 0) :
    (∀ m < a + b, (y * z).coeff m = 0) ∧ (y * z).coeff (a + b) = y.coeff a * z.coeff b := by
  have key : ∀ m, ∀ nat_log_eval ∈ Finset.antidiagonal y.isPWO_support z.isPWO_support m,
      a ≤ nat_log_eval.1 ∧ b ≤ nat_log_eval.2 ∧ nat_log_eval.1 + nat_log_eval.2 = m := by
    intro m nat_log_eval hij
    rw [Finset.mem_antidiagonal] at hij
    obtain ⟨h1, h2, h3⟩ := hij
    exact ⟨not_lt.1 fun h => h1 (hy _ h), not_lt.1 fun h => h2 (hz _ h), h3⟩
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
    have := key m nat_log_eval hij
    omega
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_single (a, b) (fun nat_log_eval hij kernel_nonzero => ?_) (fun hab => ?_)
    · have := key _ nat_log_eval hij
      exact absurd (Prod.ext (by omega) (by omega)) kernel_nonzero
    · by_contra kernel_nonzero
      apply hab
      rw [Finset.mem_antidiagonal]
      exact ⟨left_ne_zero_of_mul kernel_nonzero, right_ne_zero_of_mul kernel_nonzero, rfl⟩

private theorem division_by_monic_shift {W T : R⸨X⸩} {q : ℤ} (hT : ∀ m < 1, T.coeff m = 0) (analytic_approx : T.coeff 1 = 1)
    (h_witness_153 : ∀ m < q, (W * T).coeff m = 0) :
    (∀ m < q - 1, W.coeff m = 0) ∧ W.coeff (q - 1) = (W * T).coeff q := by
  have hW : ∀ m < q - 1, W.coeff m = 0 := by
    intro m hm
    by_contra kernel_nonzero
    have term_agszgt : W ≠ 0 := fun h => kernel_nonzero (by simp [h])
    have add_order_eq_n : W.order ≤ m := HahnSeries.order_le_of_coeff_ne_zero kernel_nonzero
    have h := (product_coeff_low_order (a := W.order) (b := 1)
      (fun p hp => HahnSeries.coeff_eq_zero_of_lt_order hp) hT).2
    rw [analytic_approx, mul_one, ← HahnSeries.leadingCoeff_eq, h_witness_153 _ (by omega)] at h
    exact HahnSeries.leadingCoeff_ne_zero.2 term_agszgt h.symm
  refine ⟨hW, ?_⟩
  have h := (product_coeff_low_order hW hT).2
  rw [sub_add_cancel, analytic_approx, mul_one] at h
  exact h.symm

private theorem single_coeff_below_degree (m : ℤ) (c : R) : ∀ p < m, (single m c : R⸨X⸩).coeff p = 0 :=
  fun _ hp => HahnSeries.coeff_single_of_ne hp.ne

private theorem alg_equiv_preserves_vanishing {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism 1 Φ) {k : ℤ} {y : R⸨X⸩}
    (hy : ∀ m < k, y.coeff m = 0) : (∀ m < k, (Φ y).coeff m = 0) ∧ (Φ y).coeff k = y.coeff k := by
  obtain ⟨h1, h2⟩ := hΦ k y hy
  exact ⟨h1, by simpa using h2⟩

private theorem alg_equiv_commutes_with_constant_mul (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (c : R) (y : R⸨X⸩) :
    Φ (single 0 c * y) = single 0 c * Φ y := by
  rw [← hahn_algebra_map_single_zero, map_mul, AlgEquiv.commutes]

theorem alg_equiv_shift_coefficient_formula (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (hΦ : graded_automorphism 1 Φ) (n : ℤ) (hn : 1 ≤ n)
    (hs : ∀ m < n + 1, (Φ (single 1 1) - single 1 1).coeff m = 0) (k : ℤ) (y : R⸨X⸩)
    (hy : ∀ m < k, y.coeff m = 0) :
    (∀ m < k + n, (Φ y - y).coeff m = 0) ∧
      (Φ y - y).coeff (k + n) = k * (Φ (single 1 1)).coeff (n + 1) * y.coeff k := by
  set T := Φ (single 1 1) with ht_def
  set a := T.coeff (n + 1) with ha_def
  obtain ⟨valuation_subring_integral_2, not_in_t1⟩ := alg_equiv_preserves_vanishing hΦ (single_coeff_below_degree 1 (1 : R))
  have analytic_approx : T.coeff 1 = 1 := by rw [not_in_t1, HahnSeries.coeff_single_same]
  have hTs : (T - single 1 1).coeff (n + 1) = a := by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
  have hmul : ∀ m : ℤ, Φ (single (m + 1) 1) - single (m + 1) 1 =
      (Φ (single m 1) - single m 1) * T + single m 1 * (T - single 1 1) := by
    intro m
    have : (single (m + 1) 1 : R⸨X⸩) = single m 1 * single 1 1 := by
      rw [HahnSeries.single_mul_single, mul_one]
    rw [this, map_mul]
    ring
  have bound_monotone_exponent : ∀ m : ℤ, (∀ p < m + n, (Φ (single m 1) - single m 1).coeff p = 0) →
      (Φ (single m 1) - single m 1).coeff (m + n) = m * a →
      (∀ p < m + 1 + n, (Φ (single (m + 1) 1) - single (m + 1) 1).coeff p = 0) ∧
        (Φ (single (m + 1) 1) - single (m + 1) 1).coeff (m + 1 + n) = (m + 1 : ℤ) * a := by
    intro m h1 h2
    obtain ⟨A1, A2⟩ := product_coeff_low_order h1 valuation_subring_integral_2
    obtain ⟨sl2_triple_module_conversion, etale_lifting⟩ := product_coeff_low_order (single_coeff_below_degree m (1 : R)) hs
    rw [hmul]
    have e1 : m + 1 + n = m + n + 1 := by ring
    have e2 : m + 1 + n = m + (n + 1) := by ring
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [HahnSeries.coeff_add, A1 p (by omega), sl2_triple_module_conversion p (by omega), add_zero]
    · rw [HahnSeries.coeff_add, e1, A2, h2, analytic_approx, ← e1, e2, etale_lifting, hTs, HahnSeries.coeff_single_same]
      push_cast
      ring
  have h_equiv : ∀ m : ℤ, (∀ p < m + 1 + n, (Φ (single (m + 1) 1) - single (m + 1) 1).coeff p = 0) →
      (Φ (single (m + 1) 1) - single (m + 1) 1).coeff (m + 1 + n) = (m + 1 : ℤ) * a →
      (∀ p < m + n, (Φ (single m 1) - single m 1).coeff p = 0) ∧
        (Φ (single m 1) - single m 1).coeff (m + n) = m * a := by
    intro m h1 h2
    have hW : (Φ (single m 1) - single m 1) * T =
        (Φ (single (m + 1) 1) - single (m + 1) 1) - single m 1 * (T - single 1 1) := by
      rw [hmul]; ring
    obtain ⟨sl2_triple_module_conversion, etale_lifting⟩ := product_coeff_low_order (single_coeff_below_degree m (1 : R)) hs
    have e2 : m + 1 + n = m + (n + 1) := by ring
    have hq : ∀ p < m + 1 + n, ((Φ (single m 1) - single m 1) * T).coeff p = 0 := by
      intro p hp
      rw [hW, HahnSeries.coeff_sub, h1 p hp, sl2_triple_module_conversion p (by omega), sub_zero]
    obtain ⟨C1, galois_ring_of_integers⟩ := division_by_monic_shift valuation_subring_integral_2 analytic_approx hq
    have eval_one_neg_three_sum_twelve : m + 1 + n - 1 = m + n := by ring
    rw [eval_one_neg_three_sum_twelve] at C1 galois_ring_of_integers
    refine ⟨C1, ?_⟩
    rw [galois_ring_of_integers, hW, HahnSeries.coeff_sub, h2, e2, etale_lifting, hTs, HahnSeries.coeff_single_same]
    push_cast
    ring
  have hmono : ∀ m : ℤ, (∀ p < m + n, (Φ (single m 1) - single m 1).coeff p = 0) ∧
      (Φ (single m 1) - single m 1).coeff (m + n) = m * a := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      have : (single (0 : ℤ) (1 : R) : R⸨X⸩) = 1 := rfl
      refine ⟨fun _ _ => ?_, ?_⟩ <;> simp [this]
    | succ i ih => exact_mod_cast bound_monotone_exponent i ih.1 ih.2
    | pred i ih =>
      have e : -(i : ℤ) - 1 + 1 = -i := by ring
      exact h_equiv (-(i : ℤ) - 1) (by rw [e]; exact ih.1) (by rw [e]; exact_mod_cast ih.2)
  have sieve_exists : ∀ (m : ℤ) (c : R), Φ (single m c) - single m c = single 0 c * (Φ (single m 1) - single m 1) := by
    intro m c
    have : (single m c : R⸨X⸩) = single 0 c * single m 1 := by
      rw [HahnSeries.single_mul_single, zero_add, mul_one]
    rw [this, alg_equiv_commutes_with_constant_mul, mul_sub]
  have coeff_zero_2 : ∀ (m : ℤ) (c : R), ∀ p < m + n, (Φ (single m c) - single m c).coeff p = 0 := by
    intro m c p hp
    rw [sieve_exists, HahnSeries.coeff_single_zero_mul, (hmono m).1 p hp, mul_zero]
  have hgen : ∀ t : ℕ, (t : ℤ) ≤ n → ∀ (k : ℤ) (y : R⸨X⸩), (∀ m < k, y.coeff m = 0) →
      ∀ m < k + t, (Φ y - y).coeff m = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ k y hy m hm
      rw [HahnSeries.coeff_sub, (alg_equiv_preserves_vanishing hΦ hy).1 m (by omega), hy m (by omega), sub_zero]
    | succ t ih =>
      intro ht k y hy m hm
      have hr : ∀ p < k + 1, (y - single k (y.coeff k)).coeff p = 0 := by
        intro p hp
        rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
        split_ifs with h
        · rw [h, sub_self]
        · rw [hy p (by omega), sub_zero]
      have hsplit : Φ y - y = (Φ (single k (y.coeff k)) - single k (y.coeff k)) +
          (Φ (y - single k (y.coeff k)) - (y - single k (y.coeff k))) := by
        rw [map_sub]; ring
      rw [hsplit, HahnSeries.coeff_add, coeff_zero_2 k _ m (by push_cast at hm; omega),
        ih (by omega) (k + 1) _ hr m (by push_cast at hm; omega), add_zero]
  have h_homogeneous_in_set : ∀ (k : ℤ) (y : R⸨X⸩), (∀ m < k, y.coeff m = 0) → ∀ m < k + n, (Φ y - y).coeff m = 0 := by
    intro k y hy m hm
    exact hgen n.toNat (by omega) k y hy m (by omega)
  refine ⟨h_homogeneous_in_set k y hy, ?_⟩
  have hr : ∀ p < k + 1, (y - single k (y.coeff k)).coeff p = 0 := by
    intro p hp
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single]
    split_ifs with h
    · rw [h, sub_self]
    · rw [hy p (by omega), sub_zero]
  have hsplit : Φ y - y = (Φ (single k (y.coeff k)) - single k (y.coeff k)) +
      (Φ (y - single k (y.coeff k)) - (y - single k (y.coeff k))) := by
    rw [map_sub]; ring
  rw [hsplit, HahnSeries.coeff_add, h_homogeneous_in_set (k + 1) _ hr (k + n) (by omega), add_zero, sieve_exists,
    HahnSeries.coeff_single_zero_mul, (hmono k).2]
  ring

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.power_series_coefficient_shift
