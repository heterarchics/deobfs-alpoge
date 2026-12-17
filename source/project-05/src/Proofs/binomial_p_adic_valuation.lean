module
public import Proofs.arith_progression_divisibility

@[expose] public section

namespace valuation_height_bounds_4

private lemma arithmetic_sequence_positive {n : ℕ} (d : ℕ) (hn : 0 < n) (i : ℕ) : 0 < n + i * d := by
  omega

private lemma arithmetic_term_le_last_term {n d k i : ℕ} (hi : i < k) : n + i * d ≤ arithmetic_progression_last_term n d k := by
  unfold arithmetic_progression_last_term
  have := Nat.mul_le_mul_right d (show i ≤ k - 1 by omega)
  omega

private lemma factorization_of_arithmetic_product {n d p k b : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hb : arithmetic_progression_last_term n d k < p ^ b) :
    (arithmetic_progression_product n d k).factorization p =
      ∑ j ∈ Finset.Ico 1 b, ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card := by
  unfold arithmetic_progression_product
  rw [Nat.factorization_prod (fun i _ => (arithmetic_sequence_positive d hn i).ne'), Finsupp.finsetSum_apply,
    Finset.sum_congr rfl (fun i hi => Nat.factorization_eq_card_pow_dvd_of_lt hp (arithmetic_sequence_positive d hn i)
      ((arithmetic_term_le_last_term (Finset.mem_range.mp hi)).trans_lt hb))]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem binomial_coeff_p_adic_bound {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) :
    (arithmetic_progression_product n d k).factorization p ≤ (Nat.factorial k).factorization p + Nat.log p (arithmetic_progression_last_term n d k) := by
  set L := Nat.log p (arithmetic_progression_last_term n d k)
  rw [factorization_of_arithmetic_product hn hp (Nat.lt_pow_succ_log_self hp.one_lt _),
    Nat.factorization_factorial hp (show Nat.log p k < L + 1 + Nat.log p k by omega)]
  have h_factorization_7 : ∀ j ∈ Finset.Ico 1 (L + 1),
      ((Finset.range k).filter (fun i => p ^ j ∣ n + i * d)).card ≤ k / p ^ j + 1 := fun j _ =>
    card_arith_progression_divisibility_upper n k (pow_pos hp.pos j)
      (Nat.Coprime.pow_left j (hp.coprime_iff_not_dvd.mpr hpd))
  calc _ ≤ ∑ j ∈ Finset.Ico 1 (L + 1), (k / p ^ j + 1) := Finset.sum_le_sum h_factorization_7
    _ = ∑ j ∈ Finset.Ico 1 (L + 1), k / p ^ j + L := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right
        (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))) L

theorem binomial_coeff_p_adic_exact_small {n d p : ℕ} (k : ℕ) (hn : 0 < n) (hp : p.Prime)
    (hH : arithmetic_progression_last_term n d k < p ^ 2) :
    (arithmetic_progression_product n d k).factorization p = ((Finset.range k).filter (fun i => p ∣ n + i * d)).card := by
  rw [factorization_of_arithmetic_product hn hp hH, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    pow_one]

end valuation_height_bounds_4
