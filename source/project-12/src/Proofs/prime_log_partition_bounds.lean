module

public import Mathlib

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.measure_minkowski_constructions.prime_log_partition_bounds

theorem log_prime_at_least_half_prime_log_partition_bounds_2 {P : ℕ} (hP : P.Prime) : (1 / 2 : ℝ) ≤ Real.log P := by
  have h2 : Real.log 2 ≤ Real.log P := Real.log_le_log two_pos (by exact_mod_cast hP.two_le)
  linarith [Real.log_two_gt_d9]

theorem prime_log_weighted_large_value_bound (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) (f : ℕ → ℝ) (h0 : ∀ P ∈ S, 0 ≤ f P) {T ε : ℝ}
    (hε : 0 < ε) (h : ∑ P ∈ S, f P * Real.log P ≤ T) : ((S.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  have ideal_restriction_norm_bound : ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤
      ∑ P ∈ S.filter fun P => ε < f P, f P * Real.log P := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun P hP => ?_
    obtain ⟨h_weighted_homog_sum, hf⟩ := mem_filter.1 hP
    exact mul_le_mul hf.le (log_prime_at_least_half_prime_log_partition_bounds_2 (hS P h_weighted_homog_sum)) (by norm_num) (h0 P h_weighted_homog_sum)
  have hsub : ∑ P ∈ S.filter fun P => ε < f P, f P * Real.log P ≤ ∑ P ∈ S, f P * Real.log P :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun P hP _ =>
      mul_nonneg (h0 P hP) (Real.log_natCast_nonneg P)
  rw [le_div_iff₀ hε]
  linarith

theorem prime_factors_card_le_log {u : ℤ} (h0 : u ≠ 0) {T : ℝ} (hu : (|u| : ℝ) ≤ Real.exp T) :
    (u.natAbs.primeFactors.card : ℝ) ≤ 2 * T := by
  have hpos : 0 < u.natAbs := Int.natAbs_pos.2 h0
  have H_product_rule : ((∏ P ∈ u.natAbs.primeFactors, P : ℕ) : ℝ) ≤ Real.exp T := by
    refine le_trans (Nat.cast_le.2 (Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd _))) ?_
    rwa [Nat.cast_natAbs, Int.cast_abs]
  have kernel_nonzero_3 : ∀ P ∈ u.natAbs.primeFactors, (P : ℝ) ≠ 0 := fun P hP => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hP).ne_zero
  have nonvanishing_log_representation : ∑ P ∈ u.natAbs.primeFactors, Real.log P ≤ T := by
    rw [← Real.log_prod kernel_nonzero_3, Real.log_le_iff_le_exp (lt_of_le_of_ne (by positivity) (prod_ne_zero_iff.2 kernel_nonzero_3).symm)]
    rwa [Nat.cast_prod] at H_product_rule
  have hcard := card_nsmul_le_sum u.natAbs.primeFactors (fun P => Real.log P) (1 / 2)
    fun P hP => log_prime_at_least_half_prime_log_partition_bounds_2 (Nat.prime_of_mem_primeFactors hP)
  rw [nsmul_eq_mul] at hcard
  linarith

theorem existence_bounded_coupling {α : Type*} [DecidableEq α] (f : α → ℝ) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (S : Finset α)
    (hf : ∀ a ∈ S, f a ≤ L) (hS : T ≤ ∑ a ∈ S, f a) : ∃ B ⊆ S, T - L ≤ ∑ a ∈ B, f a ∧ ∑ a ∈ B, f a ≤ T := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp at hS ⊢; exact ⟨by linarith, hT⟩⟩
  | insert a S ha ih =>
    by_cases h : T ≤ ∑ b ∈ S, f b
    · obtain ⟨B, hB, top_val_eq⟩ := ih (fun b hb => hf b (mem_insert_of_mem hb)) h
      exact ⟨B, hB.trans (subset_insert _ _), top_val_eq⟩
    · rw [sum_insert ha] at hS
      exact ⟨S, subset_insert _ _, by linarith [hf a (mem_insert_self _ _)], (not_le.1 h).le⟩

theorem equal_size_disjoint_partition {α : Type*} [DecidableEq α] (S : Finset α) {m k : ℕ} (h : m * k ≤ S.card) :
    ∃ Q : Fin m → Finset α, (∀ b, Q b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (Q b) (Q b')) ∧ ∀ b, (Q b).card = k := by
  obtain ⟨e⟩ : Nonempty (Fin m × Fin k ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  have hinj : Function.Injective fun p => (e p : α) := Subtype.val_injective.comp e.injective
  refine ⟨fun b => univ.image fun j => (e (b, j) : α), fun b a ha => ?_, fun b b' kernel_nonzero_3 => ?_, fun b => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact (e (b, j)).2
  · refine disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    obtain ⟨j', -, hj⟩ := mem_image.1 ha'
    exact kernel_nonzero_3 (congrArg Prod.fst (hinj hj)).symm
  · rw [card_image_of_injective _ fun j j' hj => (Prod.ext_iff.1 (hinj hj)).2]
    simp

theorem prime_disjoint_product_log_bound (S : Finset ℕ) (hS : ∀ P ∈ S, P.Prime) {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (nonvanishing_log_representation : ∀ P ∈ S, Real.log P ≤ L) (m : ℕ) (hcard : m * (2 * T + 1) ≤ S.card) :
    ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      ∀ b, T - L ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ T := by
  have hk : m * ⌈2 * T⌉₊ ≤ S.card := by
    have : ((m * ⌈2 * T⌉₊ : ℕ) : ℝ) ≤ m * (2 * T + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (by linarith)).le (Nat.cast_nonneg _)
    exact_mod_cast this.trans hcard
  obtain ⟨Q, h_q_lt_two_pow, hdisj, hQ⟩ := equal_size_disjoint_partition S hk
  have top_val_eq : ∀ b, T ≤ ∑ P ∈ Q b, Real.log P := fun b => by
    have h1 := card_nsmul_le_sum (Q b) (fun P => Real.log P) (1 / 2) fun P hP => log_prime_at_least_half_prime_log_partition_bounds_2 (hS P (h_q_lt_two_pow b hP))
    rw [hQ b, nsmul_eq_mul] at h1
    linarith [Nat.le_ceil (2 * T)]
  choose B h_common_denom_2 hB using fun b =>
    existence_bounded_coupling (fun P : ℕ => Real.log P) hT hL (Q b) (fun P hP => nonvanishing_log_representation P (h_q_lt_two_pow b hP)) (top_val_eq b)
  refine ⟨B, fun b => (h_common_denom_2 b).trans (h_q_lt_two_pow b), fun b b' kernel_nonzero_3 => (hdisj kernel_nonzero_3).mono (h_common_denom_2 b) (h_common_denom_2 b'), fun b => ?_⟩
  rw [Nat.cast_prod, Real.log_prod fun P hP => by exact_mod_cast (hS P (h_q_lt_two_pow b (h_common_denom_2 b hP))).ne_zero]
  exact hB b

end entropy_decomposition_determinant.measure_minkowski_constructions.prime_log_partition_bounds
