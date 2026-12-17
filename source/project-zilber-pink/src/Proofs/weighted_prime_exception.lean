module
public import Proofs.sieve_truncated_sequence
public import Proofs.weight_condition_algebra
public import Proofs.theta_prime_sum_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace prime_weight_structure
variable (ω : prime_weight_structure)

theorem weight_sum_equals_one {T : Finset Nat.Primes} (h : ω.S ⊆ T) : ∑ P ∈ T, ω.w P = 1 := by
  exact weight_condition_algebra.weight_sum_equals_one ω h

theorem weight_exception_sum_bound.mono {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.weight_exception_sum_bound ε Q) (hε : ε ≤ ε')
    (hQ : ∀ P ∈ ω.S, Q P → Q' P) : ω.weight_exception_sum_bound ε' Q' := by
  exact weight_condition_algebra.weight_exception_sum_bound.mono ω h hε hQ

theorem zero_of_all {Q : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, Q P) : ω.weight_exception_sum_bound 0 Q := by
  exact weight_condition_algebra.zero_of_all ω h

theorem weight_exception_sum_bound.tower_le_prod {ε ε' : ℝ} {Q Q' : Nat.Primes → Prop} (h : ω.weight_exception_sum_bound ε Q) (h' : ω.weight_exception_sum_bound ε' Q') :
    ω.weight_exception_sum_bound (ε + ε') fun P => Q P ∧ Q' P := by
  exact weight_condition_algebra.weight_exception_sum_bound.tower_le_prod ω h h'

theorem weight_condition_finset_sum {ι : Type} (s : Finset ι) (ε : ι → ℝ) (Q : ι → Nat.Primes → Prop)
    (h : ∀ i ∈ s, ω.weight_exception_sum_bound (ε i) (Q i)) : ω.weight_exception_sum_bound (∑ i ∈ s, ε i) fun P => ∀ i ∈ s, Q i P := by
  exact weight_condition_algebra.weight_condition_finset_sum ω s ε Q h

theorem from_weighted_log_bound (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {B K : ℝ} (hK : 0 < K)
    (hB : ∑ P ∈ ω.S, f P * Real.log P ≤ B) : ω.weight_exception_sum_bound (B / (K * ω.Λ)) fun P => f P < K := by
  classical
  unfold weight_exception_sum_bound
  have h_compact : 0 < K * ω.Λ := mul_pos hK ω.h_lambda_positive
  have nonvanishing_log_representation : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  refine le_trans (Finset.sum_le_sum (g := fun P => f P * Real.log P / (K * ω.Λ)) fun P hP => ?_) ?_
  · rw [Finset.mem_filter] at hP
    have hfK : K ≤ f P := not_lt.mp hP.2
    calc ω.w P ≤ Real.log P / ω.Λ := ω.schwarz_lemma_with_log_term P hP.1
      _ = K * Real.log P / (K * ω.Λ) := by field_simp
      _ ≤ f P * Real.log P / (K * ω.Λ) := by gcongr
  · rw [← Finset.sum_div]
    gcongr
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hB
    intro P _ _
    exact mul_nonneg (hf P) (nonvanishing_log_representation P)

theorem weight_exception_sum_bound.exists {ε : ℝ} {Q : Nat.Primes → Prop} (h : ω.weight_exception_sum_bound ε Q) (hε : ε < 1) : ∃ P ∈ ω.S, Q P := by
  classical
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  unfold weight_exception_sum_bound at h
  rw [Finset.filter_true_of_mem (fun P hP => kernel_nonzero P hP), ω.gaussian_sum_one_dim_bound] at h
  linarith

theorem weight_exception_sum_bound.witness_bound {ε B : ℝ} {Q : Nat.Primes → Prop} (h : ω.weight_exception_sum_bound ε Q) (hε : ε < 1)
    (g : Nat.Primes → ℝ) (hg : ∀ P, 0 ≤ g P) (hB : ∑ P ∈ ω.S, ω.w P * g P ≤ B) :
    ∃ P ∈ ω.S, Q P ∧ g P ≤ B / (1 - ε) := by
  classical
  by_contra kernel_nonzero
  push_neg at kernel_nonzero
  unfold weight_exception_sum_bound at h
  have hsplit := Finset.sum_filter_add_sum_filter_not ω.S Q ω.w
  rw [ω.gaussian_sum_one_dim_bound] at hsplit
  have ht_result : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε := by convert h
  have cone_satisfaction : 1 - ε ≤ ∑ P ∈ ω.S.filter Q, ω.w P := by linarith
  have one_plus_eps_pos : 0 < 1 - ε := by linarith
  have hsub : ∑ P ∈ ω.S.filter Q, ω.w P * g P ≤ ∑ P ∈ ω.S, ω.w P * g P :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (ω.nonneg P) (hg P)
  rcases lt_or_ge B 0 with hB0 | hB0
  · have : 0 ≤ ∑ P ∈ ω.S, ω.w P * g P := Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)
    linarith
  · obtain ⟨P₀, hP₀, hw₀⟩ : ∃ P ∈ ω.S.filter Q, 0 < ω.w P := by
      by_contra cubic_diophantine_bound_for_helper_fn
      push_neg at cubic_diophantine_bound_for_helper_fn
      have : ∑ P ∈ ω.S.filter Q, ω.w P ≤ 0 := Finset.sum_nonpos cubic_diophantine_bound_for_helper_fn
      linarith
    have hlt : ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) < ∑ P ∈ ω.S.filter Q, ω.w P * g P := by
      apply Finset.sum_lt_sum
      · intro P hP
        rw [Finset.mem_filter] at hP
        exact mul_le_mul_of_nonneg_left (kernel_nonzero P hP.1 hP.2).le (ω.nonneg P)
      · refine ⟨P₀, hP₀, ?_⟩
        rw [Finset.mem_filter] at hP₀
        exact mul_lt_mul_of_pos_left (kernel_nonzero P₀ hP₀.1 hP₀.2) hw₀
    have hc : B ≤ ∑ P ∈ ω.S.filter Q, ω.w P * (B / (1 - ε)) := by
      rw [← Finset.sum_mul]
      calc B = (1 - ε) * (B / (1 - ε)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right cone_satisfaction (div_nonneg hB0 one_plus_eps_pos.le)
    linarith

theorem weighted_sum_bound_by_pointwise {g : Nat.Primes → ℝ} {B : ℝ} (h : ∀ P ∈ ω.S, g P ≤ B) : ∑ P ∈ ω.S, ω.w P * g P ≤ B := by
  exact weight_condition_algebra.weighted_sum_bound_by_pointwise ω h

end prime_weight_structure

theorem prime_weight_structure_exists_for_large_x {x : ℝ} (hx : 10 ^ 6 ≤ x) : ∃ ω : prime_weight_structure,
    ω.S = primes_in_interval_additive_combinatorics_sieve x (4 * x) ∧ ω.Λ = ∑ P ∈ primes_in_interval_additive_combinatorics_sieve x (4 * x), Real.log P ∧ x ≤ ω.Λ ∧
    (∀ P ∈ ω.S, ω.w P = Real.log P / ω.Λ) ∧ ω.bounded_support_step x (4 * x) ∧
    ∀ (ε : ℝ) (Q : Nat.Primes → Prop), ω.weight_exception_sum_bound ε Q ↔ small_primes_log_sum_bound x (4 * x) ε Q := by
  classical
  set Λ₀ := ∑ P ∈ primes_in_interval_additive_combinatorics_sieve x (4 * x), Real.log P with le_max_left_2
  have nonvanishing_log_representation : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hmem : ∀ P : Nat.Primes, P ∈ primes_in_interval_additive_combinatorics_sieve x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primes_up_to_additive_combinatorics_sieve_2 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primes_up_to_additive_combinatorics_sieve_2 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : Λ₀ = ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)),
      Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  have top_val_eq : x ≤ Λ₀ := by
    rw [heq]
    exact additive_combinatorics_sieve.chebyshev_theta_lower_bound.sum_log_primes_lower_bound hx
  have h_lambda_pos : 0 < Λ₀ := by linarith
  refine ⟨⟨primes_in_interval_additive_combinatorics_sieve x (4 * x), fun P => if P ∈ primes_in_interval_additive_combinatorics_sieve x (4 * x) then Real.log P / Λ₀ else 0, Λ₀, h_lambda_pos,
    ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, top_val_eq, ?_, ?_, ?_⟩
  · intro P hP
    rw [hmem] at hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith [hP.2]
    exact_mod_cast h7
  · intro P
    split_ifs
    · exact div_nonneg (nonvanishing_log_representation P) h_lambda_pos.le
    · exact le_refl 0
  · intro P hP
    rw [if_neg hP]
  · show ∑ P ∈ primes_in_interval_additive_combinatorics_sieve x (4 * x), (if P ∈ primes_in_interval_additive_combinatorics_sieve x (4 * x) then Real.log P / Λ₀ else 0) = 1
    rw [Finset.sum_ite_of_true (fun P hP => hP), ← Finset.sum_div, ← le_max_left_2, div_self h_lambda_pos.ne']
  · intro P hP
    rw [if_pos hP]
  · intro P hP
    exact if_pos hP
  · intro P hP
    rw [hmem] at hP
    refine ⟨hP.2, ?_⟩
    have h1 : (P : ℕ) ≤ ⌊4 * x⌋₊ := by omega
    have h2 : ((P : ℕ) : ℝ) ≤ (⌊4 * x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 := Nat.floor_le (show (0 : ℝ) ≤ 4 * x by linarith)
    linarith
  · intro ε Q
    unfold prime_weight_structure.weight_exception_sum_bound small_primes_log_sum_bound
    show ∑ P ∈ (primes_in_interval_additive_combinatorics_sieve x (4 * x)).filter (fun P => ¬ Q P),
        (if P ∈ primes_in_interval_additive_combinatorics_sieve x (4 * x) then Real.log P / Λ₀ else 0) ≤ ε ↔
      ∑ P ∈ (primes_in_interval_additive_combinatorics_sieve x (4 * x)).filter (fun P => ¬ Q P), Real.log P ≤ ε * Λ₀
    rw [Finset.sum_ite_of_true (fun P hP => (Finset.mem_filter.mp hP).1), ← Finset.sum_div,
      div_le_iff₀ h_lambda_pos]

end additive_combinatorics_sieve
