import Proofs.jacobian_chart_compatibility
import Proofs.power_series_basis_span

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.integrality_power_series
open bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting MvPolynomial HahnSeries

variable {R : Type} [CommRing R]

private theorem of_int_power_series_negative_coeff_zero (q : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (ofPowerSeries ℤ R q).coeff n = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨m, rfl⟩
  simp at hn
  omega

private def shifted_polynomial_map (k : ℕ) (x : R⸨X⸩) : PowerSeries R := PowerSeries.mk fun n : ℕ => x.coeff ((n : ℤ) - k)

private theorem power_series_factorization_via_shift (x : R⸨X⸩) (k : ℕ) (hx : ∀ n < -(k : ℤ), x.coeff n = 0) :
    x = single (-(k : ℤ)) 1 * ofPowerSeries ℤ R (shifted_polynomial_map k x) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + -(k : ℤ) := ⟨n + k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with h | h
  · rw [of_int_power_series_negative_coeff_zero _ h, hx _ (by omega)]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ofPowerSeries_apply_coeff, shifted_polynomial_map, PowerSeries.coeff_mk]
    congr 1

theorem product_coefficient_shift_formula {k l : ℕ} {y z : R⸨X⸩} (hy : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hz : ∀ n < -(l : ℤ), z.coeff n = 0) (w : ℕ) :
    (y * z).coeff ((w : ℤ) - (k + l : ℕ)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal w, y.coeff ((p.1 : ℤ) - k) * z.coeff ((p.2 : ℤ) - l) := by
  have h : y * z = single (-((k + l : ℕ) : ℤ)) 1 * ofPowerSeries ℤ R (shifted_polynomial_map k y * shifted_polynomial_map l z) := by
    conv_lhs => rw [power_series_factorization_via_shift y k hy, power_series_factorization_via_shift z l hz]
    have hs : single (-((k + l : ℕ) : ℤ)) (1 : R) = single (-(k : ℤ)) 1 * single (-(l : ℤ)) 1 := by
      rw [single_mul_single, mul_one, show -((k + l : ℕ) : ℤ) = -(k : ℤ) + -(l : ℤ) by push_cast; ring]
    rw [map_mul, hs, mul_mul_mul_comm]
  have hw : ((w : ℤ) - (k + l : ℕ)) = (w : ℤ) + -((k + l : ℕ) : ℤ) := by ring
  rw [h, hw, coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff, PowerSeries.coeff_mul]
  simp only [shifted_polynomial_map, PowerSeries.coeff_mk]

private theorem laurent_mul_vanishing {k l : ℕ} {y z : R⸨X⸩} (hy : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hz : ∀ n < -(l : ℤ), z.coeff n = 0) : ∀ n < -((k + l : ℕ) : ℤ), (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : nat_log_eval.1 < -(k : ℤ)
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by push_cast at hn; omega), mul_zero]

theorem integrality_product_closed (S : Subring R) {k l M : ℕ} {y z : R⸨X⸩} (hy0 : ∀ n < -(k : ℤ), y.coeff n = 0)
    (norm_nonneg_z : ∀ n < -(l : ℤ), z.coeff n = 0) (hy : coeffs_in_set_up_to_degree (S : Set R) k M y)
    (hz : coeffs_in_set_up_to_degree (S : Set R) l M z) : coeffs_in_set_up_to_degree (S : Set R) (k + l) M (y * z) := by
  intro w hw
  rw [product_coefficient_shift_formula hy0 norm_nonneg_z w]
  refine Subring.sum_mem S fun p hp => S.mul_mem ?_ ?_
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact hy _ (by omega)
  · have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    exact hz _ (by omega)

private theorem one_is_integral : leading_term_at_k 0 (1 : R⸨X⸩) := by
  refine ⟨by simp, fun n hn => ?_⟩
  have h : n ≠ 0 := by omega
  simp [HahnSeries.coeff_one, h]

theorem power_preserves_order_bound {k : ℕ} {y : R⸨X⸩} (hy : leading_term_at_k k y) (n : ℕ) : leading_term_at_k (n * k) (y ^ n) := by
  induction n with
  | zero => simpa using one_is_integral
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact power_series_basis_span.weierstrass_mul ih hy

private theorem valuation_order_mul_pow_subring_aux (S : Subring R) {k M : ℕ} {y : R⸨X⸩} (hy0 : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hy : coeffs_in_set_up_to_degree (S : Set R) k M y) (n : ℕ) :
    (∀ m < -((n * k : ℕ) : ℤ), (y ^ n).coeff m = 0) ∧ coeffs_in_set_up_to_degree (S : Set R) (n * k) M (y ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun m hm => ?_, fun w _ => ?_⟩
    · simp only [zero_mul, Nat.cast_zero, neg_zero] at hm
      have h : m ≠ 0 := by omega
      simp [HahnSeries.coeff_one, h]
    · rw [pow_zero, HahnSeries.coeff_one]
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ⟨laurent_mul_vanishing ih.1 hy0, integrality_product_closed S ih.1 hy0 ih.2 hy⟩

theorem valuation_order_mul_pow_subring (S : Subring R) {k M : ℕ} {y : R⸨X⸩} (hy0 : ∀ n < -(k : ℤ), y.coeff n = 0)
    (hy : coeffs_in_set_up_to_degree (S : Set R) k M y) (n : ℕ) : coeffs_in_set_up_to_degree (S : Set R) (n * k) M (y ^ n) :=
  (valuation_order_mul_pow_subring_aux S hy0 hy n).2

theorem aeval_mv_coeff_expand (y z : R⸨X⸩) (G : MvPolynomial (Fin 2) R) (n : ℤ) :
    (aeval ![y, z] G).coeff n = ∑ m ∈ G.support, G.coeff m * (y ^ m 0 * z ^ m 1).coeff n := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, hahn_algebra_map_single_zero,
    HahnSeries.coeff_single_mul, sub_zero]
  simp

theorem coprime_linear_comb_injOn_second_bounded {a b : ℕ} (hab : a.Coprime b) :
    Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) {m | m 1 < a} := by
  intro m hm m' hm' h
  simp only [Set.mem_ofPred_eq] at hm hm' h
  have hz : (m 0 : ℤ) * a + m 1 * b = m' 0 * a + m' 1 * b := by exact_mod_cast h
  have hd : (a : ℤ) ∣ ((m 1 : ℤ) - m' 1) * b := ⟨m' 0 - m 0, by linarith⟩
  have hd' := (Nat.isCoprime_iff_coprime.2 hab).dvd_of_dvd_mul_right hd
  have h1 : (m 1 : ℤ) - m' 1 = 0 := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; constructor <;> omega)
  have h_coeff_eq_15 : m 1 = m' 1 := by omega
  have h0 : m 0 = m' 0 := by
    have h2 : ((m 0 : ℤ) - m' 0) * a = 0 := by linear_combination hz - (b : ℤ) * h1
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega
  ext i
  fin_cases i
  · exact h0
  · exact h_coeff_eq_15

theorem coprime_linear_comb_injOn_first_bounded {a b : ℕ} (hab : a.Coprime b) :
    Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) {m | m 0 < b} := by
  intro m hm m' hm' h
  simp only [Set.mem_ofPred_eq] at hm hm' h
  have hz : (m 0 : ℤ) * a + m 1 * b = m' 0 * a + m' 1 * b := by exact_mod_cast h
  have hd : (b : ℤ) ∣ ((m 0 : ℤ) - m' 0) * a := ⟨m' 1 - m 1, by linarith⟩
  have hd' := (Nat.isCoprime_iff_coprime.2 hab.symm).dvd_of_dvd_mul_right hd
  have h0 : (m 0 : ℤ) - m' 0 = 0 := Int.eq_zero_of_abs_lt_dvd hd' (by rw [abs_lt]; constructor <;> omega)
  have k_nonneg : m 0 = m' 0 := by omega
  have h1 : m 1 = m' 1 := by
    have h2 : ((m 1 : ℤ) - m' 1) * b = 0 := by linear_combination hz - (a : ℤ) * h0
    rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega
  ext i
  fin_cases i
  · exact k_nonneg
  · exact h1

private theorem valuation_order_mul_pow_product {a b : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z) (m : Fin 2 →₀ ℕ) :
    leading_term_at_k (m 0 * a + m 1 * b) (y ^ m 0 * z ^ m 1) :=
  power_series_basis_span.weierstrass_mul (power_preserves_order_bound hy _) (power_preserves_order_bound hz _)

theorem aeval_coeff_at_neg_degree_bound {a b N : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z)
    (G : MvPolynomial (Fin 2) R) (hN : ∀ m ∈ G.support, m 0 * a + m 1 * b ≤ N) :
    (∀ n < -(N : ℤ), (aeval ![y, z] G).coeff n = 0) ∧
      (aeval ![y, z] G).coeff (-(N : ℤ)) = ∑ m ∈ G.support with m 0 * a + m 1 * b = N, G.coeff m := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [aeval_mv_coeff_expand]
    refine Finset.sum_eq_zero fun m hm => ?_
    have := hN m hm
    rw [(valuation_order_mul_pow_product hy hz m).2 n (by omega), mul_zero]
  · rw [aeval_mv_coeff_expand, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := hN m hm
    split_ifs with h
    · rw [← h, (valuation_order_mul_pow_product hy hz m).1, mul_one]
    · rw [(valuation_order_mul_pow_product hy hz m).2 _ (by omega), mul_zero]

theorem homogeneous_poly_vanishing {a b : ℕ} {y z : R⸨X⸩} (hy : leading_term_at_k a y) (hz : leading_term_at_k b z)
    {G : MvPolynomial (Fin 2) R}
    (hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) G.support)
    (h : aeval ![y, z] G = 0) : G = 0 := by
  by_contra hG
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_of_ne_empty
    (by rwa [Ne, MvPolynomial.support_eq_empty])) (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
  have key := (aeval_coeff_at_neg_degree_bound hy hz G (N := G.support.sup fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    fun m' hm' => Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm').2
  rw [h, HahnSeries.coeff_zero, Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, hmax.symm⟩)] at key
  · exact (MvPolynomial.mem_support_iff.1 hm) key.symm
  · intro m' hm' kernel_nonzero
    exact absurd (hinj (Finset.mem_filter.1 hm').1 hm ((Finset.mem_filter.1 hm').2.trans hmax)) kernel_nonzero

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.integrality_power_series
