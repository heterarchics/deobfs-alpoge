module

public import Proofs.bivariate_counting_estimate

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd Finset

private theorem prime_power_divisibility_lemma {q c x : ℤ} (hq : Prime q) {i j : ℕ}
    (hc : ¬q ^ (i + 1) ∣ c) (h : q ^ (i + j) ∣ c * x) : q ^ j ∣ x := by
  rw [← emultiplicity_lt_iff_not_dvd] at hc
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hq] at h
  rw [pow_dvd_iff_le_emultiplicity]
  generalize emultiplicity q c = d at hc h
  generalize emultiplicity q x = e at h ⊢
  induction d using ENat.recTopCoe with
  | top => exact absurd hc not_top_lt
  | coe d =>
    induction e using ENat.recTopCoe with
    | top => exact le_top
    | coe e => norm_cast at hc h ⊢; omega

private theorem p6_not_divides_B_when_p12_divides_D {p : ℕ} (hp : p = 2 ∨ p = 3) {A B : ℤ}
    (h_main_bound_2 : not_highly_divisible p A B) (hD : (p : ℤ) ^ 12 ∣ elliptic_curve_discriminant A B) : ¬(p : ℤ) ^ 6 ∣ B := by
  intro hB
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (by rcases hp with rfl | rfl <;> norm_num)
  refine h_main_bound_2 ⟨?_, hB⟩
  have etale_lifting_3 : (p : ℤ) ^ 12 ∣ 27 * B ^ 2 :=
    Dvd.dvd.mul_left (by simpa [← pow_mul] using pow_dvd_pow_of_dvd hB 2) 27
  have coeff_map_2 : (p : ℤ) ^ (2 + 10) ∣ 4 * A ^ 3 := by
    rw [show 4 * A ^ 3 = elliptic_curve_discriminant A B - 27 * B ^ 2 by unfold elliptic_curve_discriminant; ring]
    exact dvd_sub hD etale_lifting_3
  have eval_sum_result := prime_power_divisibility_lemma hq (by rcases hp with rfl | rfl <;> norm_num) coeff_map_2
  rw [pow_three] at eval_sum_result
  by_contra hA
  have h7 := prime_power_divisibility_lemma (i := 3) (j := 7) hq hA eval_sum_result
  exact hA (prime_power_divisibility_lemma (i := 3) hq hA h7)

private theorem p_pow_k_minus_9_divides_B_diff_or_sum {p k : ℕ} (hp : p = 2 ∨ p = 3) (hk : 12 ≤ k)
    {A B B' : ℤ} (h_main_bound_2 : not_highly_divisible p A B) (hD : (p : ℤ) ^ k ∣ elliptic_curve_discriminant A B)
    (hD' : (p : ℤ) ^ k ∣ elliptic_curve_discriminant A B') :
    (p : ℤ) ^ (k - 9) ∣ B - B' ∨ (p : ℤ) ^ (k - 9) ∣ B + B' := by
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (by rcases hp with rfl | rfl <;> norm_num)
  have hB := p6_not_divides_B_when_p12_divides_D hp h_main_bound_2 ((pow_dvd_pow _ hk).trans hD)
  have hX : (p : ℤ) ^ (3 + (6 + (k - 9))) ∣ 27 * ((B - B') * (B + B')) := by
    rw [show 3 + (6 + (k - 9)) = k by omega,
      show 27 * ((B - B') * (B + B')) = elliptic_curve_discriminant A B - elliptic_curve_discriminant A B' by unfold elliptic_curve_discriminant; ring]
    exact dvd_sub hD hD'
  have hX' := prime_power_divisibility_lemma hq (by rcases hp with rfl | rfl <;> norm_num) hX
  by_cases h7 : (p : ℤ) ^ 7 ∣ B - B'
  · have mul_le_scaled_3 : ¬(p : ℤ) ^ 7 ∣ B + B' := fun mul_le_scaled_3 ↦ hB <|
      prime_power_divisibility_lemma (i := 1) hq (by rcases hp with rfl | rfl <;> norm_num) <|
        show (p : ℤ) ^ (1 + 6) ∣ 2 * B by
          rw [show 2 * B = (B - B') + (B + B') by ring]; exact dvd_add h7 mul_le_scaled_3
    exact Or.inl (prime_power_divisibility_lemma hq mul_le_scaled_3 (by rwa [mul_comm] at hX'))
  · exact Or.inr (prime_power_divisibility_lemma hq h7 hX')

open Classical in
private theorem cardinality_bound_solutions_mod_pM {p k M : ℕ} (hp : p = 2 ∨ p = 3) (h_degree_bound_17 : k ≤ M) (A : ℤ) :
    #{b ∈ range (p ^ M) | not_highly_divisible p A (b : ℕ) ∧ (p : ℤ) ^ k ∣ elliptic_curve_discriminant A (b : ℕ)} * p ^ k ≤
      p ^ 12 * p ^ M := by
  set s := {b ∈ range (p ^ M) | not_highly_divisible p A (b : ℕ) ∧ (p : ℤ) ^ k ∣ elliptic_curve_discriminant A (b : ℕ)}
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  rcases le_total k 12 with hk | hk
  · rw [mul_comm (p ^ 12)]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hp1 hk)
    exact (card_filter_le _ _).trans (card_range _).le
  rcases s.eq_empty_or_nonempty with hs | ⟨b₀, hb₀⟩
  · simp [hs]
  have v_b0_lt_one := (mem_filter.1 hb₀).2
  set n := p ^ (k - 9)
  have hn : 0 < n := by positivity
  have intermediate_claim : ∀ b ∈ s, (b : ℤ) ≡ b₀ [ZMOD n] ∨ (b : ℤ) ≡ -b₀ [ZMOD n] := by
    intro b hb
    rcases p_pow_k_minus_9_divides_B_diff_or_sum hp hk v_b0_lt_one.1 v_b0_lt_one.2 (mem_filter.1 hb).2.2 with h | h
    · exact Or.inl (Int.modEq_iff_dvd.2 (by push_cast [n]; exact h))
    · refine Or.inr (Int.modEq_iff_dvd.2 ?_)
      rw [show -(b₀ : ℤ) - b = -(b₀ + b) by ring, dvd_neg]
      push_cast [n]; exact h
  have hcard : #s ≤ #(range (p ^ (M - (k - 9))) ×ˢ (univ : Finset Bool)) := by
    refine card_le_card_of_injOn (fun b ↦ (b / n, decide ((b : ℤ) ≡ b₀ [ZMOD n]))) ?_ ?_
    · intro b hb
      simp only [coe_product, coe_range, coe_univ, Set.mem_prod, Set.mem_Iio, Set.mem_univ,
        and_true]
      rw [Nat.div_lt_iff_lt_mul hn, ← pow_add, show M - (k - 9) + (k - 9) = M by omega]
      exact mem_range.1 (mem_filter.1 hb).1
    · intro b hb b' hb' hbb'
      simp only [Prod.mk.injEq, decide_eq_decide] at hbb'
      have infimum_related_value : (b : ℤ) ≡ b' [ZMOD n] := by
        rcases intermediate_claim b hb with h | h
        · exact h.trans (hbb'.2.1 h).symm
        · rcases intermediate_claim b' hb' with h' | h'
          · exact (hbb'.2.2 h').trans h'.symm
          · exact h.trans h'.symm
      have h_j_related : b % n = b' % n := Int.natCast_modEq_iff.1 infimum_related_value
      calc b = n * (b / n) + b % n := (Nat.div_add_mod b n).symm
        _ = n * (b' / n) + b' % n := by rw [hbb'.1, h_j_related]
        _ = b' := Nat.div_add_mod b' n
  simp only [card_product, card_range, card_univ, Fintype.card_bool] at hcard
  calc #s * p ^ k ≤ p ^ (M - (k - 9)) * 2 * p ^ k := Nat.mul_le_mul_right _ hcard
    _ = 2 * p ^ (M - (k - 9) + k) := by ring
    _ = 2 * p ^ (M + 9) := by rw [show M - (k - 9) + k = M + 9 by omega]
    _ ≤ p ^ 3 * p ^ (M + 9) := Nat.mul_le_mul_right _ (by rcases hp with rfl | rfl <;> norm_num)
    _ = p ^ 12 * p ^ M := by ring

theorem main_result_16 : local_density_small_primes_bound := by
  intro p hp k M h_degree_bound_17
  classical
  have hp0 : (0 : ℝ) < p := by rcases hp with rfl | rfl <;> norm_num
  have h := sum_le_sum fun a (_ : a ∈ range (p ^ M)) ↦ cardinality_bound_solutions_mod_pM hp h_degree_bound_17 (a : ℤ)
  rw [← sum_mul, sum_const, card_range, smul_eq_mul] at h
  have height_bound_bilinear : ∀ a : ℕ, ∑ b ∈ range (p ^ M),
      indicator_prop (not_highly_divisible p a b ∧ (p : ℤ) ^ k ∣ elliptic_curve_discriminant a b) =
        #{b ∈ range (p ^ M) | not_highly_divisible p a (b : ℕ) ∧ (p : ℤ) ^ k ∣ elliptic_curve_discriminant a (b : ℕ)} := by
    intro a
    rw [natCast_card_filter]
    exact sum_congr rfl fun b _ ↦ by unfold indicator_prop; split_ifs <;> rfl
  have h_mem_filter_snd : (0 : ℝ) < ((p ^ M : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact pow_pos hp0 M
  simp only [avg_function_over_range, height_bound_bilinear]
  rw [div_le_div_iff₀ (pow_pos h_mem_filter_snd 2) (pow_pos hp0 k)]
  have h' : ((∑ a ∈ range (p ^ M), #{b ∈ range (p ^ M) |
      not_highly_divisible p a (b : ℕ) ∧ (p : ℤ) ^ k ∣ elliptic_curve_discriminant a (b : ℕ)} : ℕ) : ℝ) * (p : ℝ) ^ k ≤
        (p : ℝ) ^ 12 * ((p ^ M : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h.trans_eq (by ring)
  push_cast at h' ⊢
  exact h'

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
