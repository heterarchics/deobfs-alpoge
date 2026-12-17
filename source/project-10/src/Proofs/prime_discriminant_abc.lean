module
public import Proofs.abc_quality_growth_bound

public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

open diophantine_approximation_height_bounds

private theorem factorization_of_product_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod fun p hp => (hS p hp).ne_zero, Finset.sum_apply',
    Finset.sum_congr rfl fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply]]
  simp

private theorem prime_ge5_discriminant_div_A_implies_div_B {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ elliptic_curve_discriminant A B) (hA : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have prime_int_p := Nat.prime_iff_prime_int.mp hp
  have h_exp_lower_bound : (p : ℤ) ∣ 27 * B ^ 2 :=
    (dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)).mp hD
  rcases prime_int_p.dvd_or_dvd h_exp_lower_bound with h | h
  · have h3 : p ∣ 3 ^ 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    omega
  · exact prime_int_p.dvd_of_dvd_pow h

private theorem prime_ge5_discriminant_div_B_implies_div_A {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ elliptic_curve_discriminant A B) (hB : (p : ℤ) ∣ B) : (p : ℤ) ∣ A := by
  have prime_int_p := Nat.prime_iff_prime_int.mp hp
  have h4 : (p : ℤ) ∣ 4 * A ^ 3 :=
    (dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hB two_ne_zero) 27)).mp hD
  rcases prime_int_p.dvd_or_dvd h4 with h | h
  · have h2 : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega
  · exact prime_int_p.dvd_of_dvd_pow h

private theorem factorization_of_prime_power_times_m_pow {q : ℕ} (hq : q.Prime) (k c : ℕ) {m : ℕ}
    (hm : m ≠ 0) (p : ℕ) :
    (q ^ k * m ^ c).factorization p = (if q = p then k else 0) + c * m.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero k hq.ne_zero) (pow_ne_zero c hm), Finsupp.add_apply,
    hq.factorization_pow, Finsupp.single_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

private theorem key_inequality_r_plus_G_plus_s {p r s k n α β δ u v w G : ℕ} (hp : p = 2 ∨ p = 3 ∨ 5 ≤ p)
    (hr : r ≤ 1 ∧ (1 ≤ r → 1 ≤ u + v + w))
    (hs : s ≤ 1 ∧ (1 ≤ s → 5 ≤ p ∧ 1 ≤ α ∧ 1 ≤ β ∧ u + v + w = 0))
    (hu : u + G = (if 2 = p then 2 else 0) + 3 * α)
    (boolean_component_weight : v + G = (if 3 = p then 3 else 0) + 2 * β) (hw : w + G = δ)
    (hG : G = min ((if 2 = p then 2 else 0) + 3 * α) ((if 3 = p then 3 else 0) + 2 * β))
    (h_main_bound_2 : ¬ (4 ≤ α ∧ 6 ≤ β)) (transfer_prop_a : p = 2 → 12 ≤ k) (k_at_least_three : p = 3 → 14 ≤ k)
    (hn1 : 5 ≤ p → 1 ≤ δ → 1 ≤ n) (hn2 : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 2 ≤ n)
    (hab : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 1 ≤ β) (hba : 5 ≤ p → 1 ≤ δ → 1 ≤ β → 1 ≤ α) :
    r + G + s ≤ k + n + α + β := by
  rcases hp with rfl | rfl | h5
  · norm_num at hu boolean_component_weight hG
    have := transfer_prop_a rfl
    clear k_at_least_three hn1 hn2 hab hba hw
    omega
  · norm_num at hu boolean_component_weight hG
    have := k_at_least_three rfl
    clear transfer_prop_a hn1 hn2 hab hba hw
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hG
    rw [ite_eq_right (by omega)] at hu
    rw [ite_eq_right (by omega)] at boolean_component_weight
    clear transfer_prop_a k_at_least_three
    rcases Nat.eq_zero_or_pos δ with hδ | hδ
    · clear hn1 hn2 hab hba
      omega
    · have := hn1 h5 hδ
      replace hn2 := hn2 h5 hδ
      replace hab := hab h5 hδ
      replace hba := hba h5 hδ
      omega

theorem abc_quality_triple_implies_nat_bound_main : abc_quality_triple_implies_nat_bound := by
  intro h_pullback_struct A B h_main_bound_2 hA hB hD
  obtain ⟨-, -, -, -, h_pullback_prop⟩ := h_pullback_struct A B hA hB hD
  have ha : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hb : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hd : (elliptic_curve_discriminant A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have coeff_map_2 : 2 ^ 2 * A.natAbs ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  have etale_lifting_3 : 3 ^ 3 * B.natAbs ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have hg : discriminant_gcd A B ≠ 0 := Nat.gcd_ne_zero_left (by norm_num at coeff_map_2 ⊢; exact coeff_map_2)
  have hgA : (discriminant_gcd A B : ℤ) ∣ 4 * A ^ 3 := by
    rw [Int.natCast_dvd]
    simpa [discriminant_gcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _
  have hgB : (discriminant_gcd A B : ℤ) ∣ 27 * B ^ 2 := by
    rw [Int.natCast_dvd]
    simpa [discriminant_gcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _
  have hU : (reduced_a_invariant A B).natAbs * discriminant_gcd A B = 2 ^ 2 * A.natAbs ^ 3 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgA)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hV : (reduced_b_invariant A B).natAbs * discriminant_gcd A B = 3 ^ 3 * B.natAbs ^ 2 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgB)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hW : (sum_reduced_invariants A B).natAbs * discriminant_gcd A B = (elliptic_curve_discriminant A B).natAbs := by
    have h : sum_reduced_invariants A B * discriminant_gcd A B = elliptic_curve_discriminant A B := by
      rw [sum_reduced_invariants, add_mul, reduced_a_invariant, reduced_b_invariant, Int.ediv_mul_cancel hgA,
        Int.ediv_mul_cancel hgB, elliptic_curve_discriminant]
    rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
  have habc : (reduced_invariant_pair A B).1 * (reduced_invariant_pair A B).2 * ((reduced_invariant_pair A B).1 + (reduced_invariant_pair A B).2) =
      (reduced_a_invariant A B).natAbs * (reduced_b_invariant A B).natAbs * (sum_reduced_invariants A B).natAbs := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hg) 3) ?_
    rw [h_pullback_prop, ← hW]
    norm_num at hU hV
    rw [← hU, ← hV]
    ring
  rw [habc]
  set U := (reduced_a_invariant A B).natAbs
  set V := (reduced_b_invariant A B).natAbs
  set W := (sum_reduced_invariants A B).natAbs
  set g := discriminant_gcd A B
  have h_bound_26 : U ≠ 0 := left_ne_zero_of_mul (hU ▸ coeff_map_2)
  have hV0 : V ≠ 0 := left_ne_zero_of_mul (hV ▸ etale_lifting_3)
  have h_w_nonneg : W ≠ 0 := left_ne_zero_of_mul (hW ▸ hd)
  have h_product_ne_zero_3 : U * V * W ≠ 0 := mul_ne_zero (mul_ne_zero h_bound_26 hV0) h_w_nonneg
  have hr : radical_diophantine_approximation_height_bounds (U * V * W) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hs : coprime_large_prime_product A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  have hN : large_prime_factor_product A B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by
    have zero_character_bounded_denominator := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    split_ifs
    exacts [pow_ne_zero 2 zero_character_bounded_denominator, zero_character_bounded_denominator]
  have hK : constant_2_12_3_14 ≠ 0 := by norm_num [constant_2_12_3_14]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (by positivity)) ((Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hr hg) hs) (by positivity)).mp (Finsupp.le_def.mpr fun p => ?_))
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (mul_ne_zero hr hg) hs, Nat.factorization_mul hr hg,
    Nat.factorization_mul (by positivity) hb, Nat.factorization_mul (by positivity) ha,
    Nat.factorization_mul hK hN]
  simp only [Finsupp.add_apply]
  have factorization_eq : (U * V * W).factorization p =
      U.factorization p + V.factorization p + W.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero h_bound_26 hV0) h_w_nonneg, Nat.factorization_mul h_bound_26 hV0]
    rfl
  have prime_divides_product : p ∣ U * V * W ↔
      1 ≤ U.factorization p + V.factorization p + W.factorization p := by
    rw [hp.dvd_iff_one_le_factorization h_product_ne_zero_3, factorization_eq]
  have l_sq_dvd_eval : ∀ {z : ℤ}, z ≠ 0 → ((p : ℤ) ∣ z ↔ 1 ≤ z.natAbs.factorization p) := fun hz => by
    rw [Int.natCast_dvd, hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hz)]
  have delta_bound_hypothesis : (radical_diophantine_approximation_height_bounds (U * V * W)).factorization p ≤ 1 ∧ (1 ≤ (radical_diophantine_approximation_height_bounds (U * V * W)).factorization p →
      1 ≤ U.factorization p + V.factorization p + W.factorization p) := by
    rw [radical_diophantine_approximation_height_bounds, factorization_of_product_of_primes fun q hq => Nat.prime_of_mem_primeFactors hq]
    split_ifs with h
    · exact ⟨le_rfl, fun _ => prime_divides_product.mp (Nat.dvd_of_mem_primeFactors h)⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have h_const_apply : (coprime_large_prime_product A B).factorization p ≤ 1 ∧ (1 ≤ (coprime_large_prime_product A B).factorization p →
      5 ≤ p ∧ 1 ≤ A.natAbs.factorization p ∧ 1 ≤ B.natAbs.factorization p ∧
        U.factorization p + V.factorization p + W.factorization p = 0) := by
    rw [coprime_large_prime_product, factorization_of_product_of_primes fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1]
    split_ifs with h
    · obtain ⟨hmem, h5, product_rule_arg⟩ := Finset.mem_filter.mp h
      have hpg := Nat.dvd_of_mem_primeFactors hmem
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, prime_divides_product] at product_rule_arg
      exact ⟨le_rfl, fun _ => ⟨h5, (hp.dvd_iff_one_le_factorization ha).mp
        (hpg.trans (Nat.gcd_dvd_left _ _)), (hp.dvd_iff_one_le_factorization hb).mp
        (hpg.trans (Nat.gcd_dvd_right _ _)), by omega⟩⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have hfU : U.factorization p + g.factorization p =
      (if 2 = p then 2 else 0) + 3 * A.natAbs.factorization p := by
    rw [← factorization_of_prime_power_times_m_pow Nat.prime_two 2 3 ha, ← hU,
      Nat.factorization_mul h_bound_26 hg, Finsupp.add_apply]
  have h_f_property : V.factorization p + g.factorization p =
      (if 3 = p then 3 else 0) + 2 * B.natAbs.factorization p := by
    rw [← factorization_of_prime_power_times_m_pow Nat.prime_three 3 2 hb, ← hV,
      Nat.factorization_mul hV0 hg, Finsupp.add_apply]
  have h_orthogonal_2 : W.factorization p + g.factorization p = (elliptic_curve_discriminant A B).natAbs.factorization p := by
    rw [← hW, Nat.factorization_mul h_w_nonneg hg, Finsupp.add_apply]
  have hfg : g.factorization p = min ((2 ^ 2 * A.natAbs ^ 3).factorization p)
      ((3 ^ 3 * B.natAbs ^ 2).factorization p) := by
    rw [show g = Nat.gcd (2 ^ 2 * A.natAbs ^ 3) (3 ^ 3 * B.natAbs ^ 2) from rfl,
      Nat.factorization_gcd coeff_map_2 etale_lifting_3, Finsupp.inf_apply]
  rw [factorization_of_prime_power_times_m_pow Nat.prime_two 2 3 ha,
    factorization_of_prime_power_times_m_pow Nat.prime_three 3 2 hb] at hfg
  have h_map_degree : ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
    rintro ⟨h4, reduction_coordinate_height_dichotomy⟩
    have h_a4_ne_zero := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization ha).mpr h4)
    have a6_ne_zero := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hb).mpr reduction_coordinate_height_dichotomy)
    push_cast at h_a4_ne_zero a6_ne_zero
    exact h_main_bound_2 p hp ⟨h_a4_ne_zero, a6_ne_zero⟩
  have hK2 : p = 2 → 12 ≤ constant_2_12_3_14.factorization p := by
    rintro rfl
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hK).mp (dvd_mul_right _ _)
  have h_one_le_pow : p = 3 → 14 ≤ constant_2_12_3_14.factorization p := by
    rintro rfl
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hK).mp (dvd_mul_left _ _)
  have h_cong_result : 5 ≤ p → 1 ≤ (elliptic_curve_discriminant A B).natAbs.factorization p →
      (if (p : ℤ) ∣ A then p ^ 2 else p) ∣ large_prime_factor_product A B := fun h5 hδ =>
    Finset.dvd_prod_of_mem (fun q : ℕ => if (q : ℤ) ∣ A then q ^ 2 else q)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (hp.dvd_iff_one_le_factorization hd).mpr hδ, hd⟩, h5⟩)
  have hN1 : 5 ≤ p → 1 ≤ (elliptic_curve_discriminant A B).natAbs.factorization p →
      1 ≤ (large_prime_factor_product A B).factorization p := fun h5 hδ => by
    have h := h_cong_result h5 hδ
    split_ifs at h
    · exact (hp.dvd_iff_one_le_factorization hN).mp ((dvd_pow_self p two_ne_zero).trans h)
    · exact (hp.dvd_iff_one_le_factorization hN).mp h
  have hN2 : 5 ≤ p → 1 ≤ (elliptic_curve_discriminant A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 2 ≤ (large_prime_factor_product A B).factorization p :=
    fun h5 hδ hα => by
      have h := h_cong_result h5 hδ
      rw [ite_eq_left ((l_sq_dvd_eval hA).mpr hα)] at h
      exact (hp.pow_dvd_iff_le_factorization hN).mp h
  have hAB : 5 ≤ p → 1 ≤ (elliptic_curve_discriminant A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 1 ≤ B.natAbs.factorization p := fun h5 hδ hα =>
    (l_sq_dvd_eval hB).mp (prime_ge5_discriminant_div_A_implies_div_B hp h5 ((l_sq_dvd_eval hD).mpr hδ) ((l_sq_dvd_eval hA).mpr hα))
  have hBA : 5 ≤ p → 1 ≤ (elliptic_curve_discriminant A B).natAbs.factorization p →
      1 ≤ B.natAbs.factorization p → 1 ≤ A.natAbs.factorization p := fun h5 hδ hβ =>
    (l_sq_dvd_eval hA).mp (prime_ge5_discriminant_div_B_implies_div_A hp h5 ((l_sq_dvd_eval hD).mpr hδ) ((l_sq_dvd_eval hB).mpr hβ))
  have nonneg_eight_m0 : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hp2 := hp.two_le
  exact key_inequality_r_plus_G_plus_s (by omega) delta_bound_hypothesis h_const_apply hfU h_f_property h_orthogonal_2 hfg h_map_degree hK2 h_one_le_pow hN1 hN2 hAB hBA

end valuation_height_bounds_4.abc_discriminant_gcd
