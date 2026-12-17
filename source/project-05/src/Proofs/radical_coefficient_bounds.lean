module
public import Proofs.resultant_height_bounds_3

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

private lemma radix_one_le (m : ℕ) : 1 ≤ radical_diophantine_approximation_height_bounds m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radix_le_self {m : ℕ} (hm : m ≠ 0) : radical_diophantine_approximation_height_bounds m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma submultiplicative_valuation_height_bounds_5_2 {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) : radical_diophantine_approximation_height_bounds (m * k) ≤ radical_diophantine_approximation_height_bounds m * radical_diophantine_approximation_height_bounds k := by
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_mul hm hk, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma coprime_zero_abs_max_eq_one {a : ℤ} (hab : IsCoprime a 0) :
    max |(a : ℝ)| |((0 : ℤ) : ℝ)| = 1 := by
  have ha : |a| = 1 := by
    rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hab) with h | h <;> simp [h]
  simp only [Int.cast_zero, abs_zero]
  rw [← Int.cast_abs, ha]
  simp

private lemma coprime_max_abs_ge_one {a b : ℤ} (hab : IsCoprime a b) :
    (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  by_cases hb : b = 0
  · subst hb
    exact (coprime_zero_abs_max_eq_one hab).ge
  · refine le_max_of_le_right ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb

private lemma polynomial_coeff_bounded_valuation_height_bounds_5 (f : ℤ[X]) : ∃ H : ℕ, ∀ i, |f.coeff i| ≤ (H : ℤ) := by
  refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j).natAbs, fun i => ?_⟩
  by_cases hi : i ≤ f.natDegree
  · rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), abs_zero]
    positivity

private lemma exponential_inequality_bound_valuation_height_bounds_5 {M x y K r : ℝ} (hM : 1 ≤ M) (hxy : x ≤ y) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (h : M ^ y ≤ K * r) : 1 / (K + 1) * M ^ x ≤ r := by
  have h1 : M ^ x ≤ (K + 1) * r := by
    nlinarith [Real.rpow_le_rpow_of_exponent_le hM hxy]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
  linarith

private lemma eval_at_one_eq_eval (f : ℤ[X]) (m : ℤ) : homogenized_polynomial_value f m 1 = f.eval m := by
  simp only [homogenized_polynomial_value, one_pow, mul_one, eval_eq_sum_range]

theorem shift_preserves_property {K : ℕ → ℕ → ℕ → ℕ} (h : resultant_height_bound_general K) :
    resultant_height_bound_variant (fun e H n => K e H n + 1) := by
  intro f hf H n hH a b hab hF
  beta_reduce
  push_cast
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  set d : ℝ := (f.natDegree : ℝ)
  set k : ℝ := (K f.natDegree H n : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have h_radical_ge_one : (1 : ℝ) ≤ radical_diophantine_approximation_height_bounds (homogenized_polynomial_value f a b).natAbs := by exact_mod_cast radix_one_le _
  by_cases hb : b = 0
  · subst hb
    rw [coprime_zero_abs_max_eq_one hab, Real.one_rpow]
    nlinarith
  set M : ℝ := max |(a : ℝ)| |(b : ℝ)|
  have omega1_relation : 0 < M := one_pos.trans_le (coprime_max_abs_ge_one hab)
  have hF' : (homogenized_polynomial_value f a b).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hF
  have number_field_height_bound_main : b.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hb
  have h1 := h f hf H n hH a b hab (mul_ne_zero hb hF)
  have h2 : (radical_diophantine_approximation_height_bounds (b * homogenized_polynomial_value f a b).natAbs : ℝ) ≤ M * radical_diophantine_approximation_height_bounds (homogenized_polynomial_value f a b).natAbs := by
    rw [Int.natAbs_mul]
    have eval_rename_sum_inr_eq_aeval_map : ((radical_diophantine_approximation_height_bounds (b.natAbs * (homogenized_polynomial_value f a b).natAbs) : ℕ) : ℝ) ≤
        (b.natAbs : ℝ) * radical_diophantine_approximation_height_bounds (homogenized_polynomial_value f a b).natAbs := by
      exact_mod_cast (submultiplicative_valuation_height_bounds_5_2 number_field_height_bound_main hF').trans (Nat.mul_le_mul_right _ (radix_le_self number_field_height_bound_main))
    refine eval_rename_sum_inr_eq_aeval_map.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact le_max_right _ _
  have h3 : M ^ (d - 1 - ε) = M ^ (d - 2 - ε) * M := by
    rw [show d - 1 - ε = (d - 2 - ε) + 1 by ring, Real.rpow_add omega1_relation, Real.rpow_one]
  have h4 : M ^ (d - 2 - ε) * M ≤ k * radical_diophantine_approximation_height_bounds (homogenized_polynomial_value f a b).natAbs * M := by
    rw [← h3, mul_assoc, mul_comm _ M]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hk)
  have h5 := le_of_mul_le_mul_right h4 omega1_relation
  nlinarith

theorem property_implies_3 {K : ℕ → ℕ → ℕ → ℕ} (h : resultant_height_bound_general K) :
    eval_height_bound_valuation_height_bounds_5_3 K := by
  intro f hf H n hH m hm hfm
  have homogeneous_form_eval_diophantine_approximation_main_2 : homogenized_polynomial_value f m 1 = f.eval m := eval_at_one_eq_eval f m
  have hmax : max |(m : ℝ)| |((1 : ℤ) : ℝ)| = |(m : ℝ)| := by
    rw [Int.cast_one, abs_one, max_eq_left]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hm
  have key := h f hf H n hH m 1 isCoprime_one_right (by rw [homogeneous_form_eval_diophantine_approximation_main_2, one_mul]; exact hfm)
  rwa [hmax, homogeneous_form_eval_diophantine_approximation_main_2, one_mul] at key

theorem property_implies_4 {K : ℕ → ℕ → ℕ → ℕ} (h : resultant_height_bound_general K) : three_ideal_height_bound := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := polynomial_coeff_bounded_valuation_height_bounds_5 f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun a b hab hF => ?_⟩
  exact exponential_inequality_bound_valuation_height_bounds_5 (coprime_max_abs_ge_one hab) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (h f hf H n hH a b hab hF)

theorem property_implies {K : ℕ → ℕ → ℕ → ℕ} (h : resultant_height_bound_variant K) :
    coprime_value_lower_bound := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := polynomial_coeff_bounded_valuation_height_bounds_5 f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun a b hab hF => ?_⟩
  exact exponential_inequality_bound_valuation_height_bounds_5 (coprime_max_abs_ge_one hab) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (h f hf H n hH a b hab hF)

theorem property_implies_2 {K : ℕ → ℕ → ℕ → ℕ} (h : eval_height_bound_valuation_height_bounds_5_3 K) :
    polynomial_value_lower_bound := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := polynomial_coeff_bounded_valuation_height_bounds_5 f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun m hm hfm => ?_⟩
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact exponential_inequality_bound_valuation_height_bounds_5 hm1 (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (h f hf H n hH m hm hfm)

end valuation_height_bounds_4
