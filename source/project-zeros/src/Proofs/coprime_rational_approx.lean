module

public import Proofs.low_rank_approximation_transfer

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace cardinality_exponential_bound

theorem coprime_partial_fraction_decomposition {ι : Type} (S : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ S, 0 < q i)
    (co_intertwining : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) (c : ℤ) :
    ∃ (k : ι → ℤ) (n : ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧
      (c : ℚ) / ∏ i ∈ S, (q i : ℚ) = ∑ i ∈ S, (k i : ℚ) / q i + n := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, c, by simp, by simp⟩
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime hS (s := fun i => (q i : ℤ))).2
    ((pairwise_subtype_iff_pairwise_finset' _ fun i => (q i : ℤ)).2
      (co_intertwining.mono' fun i j => Nat.isCoprime_iff_coprime.2))
  refine ⟨fun i => c * μ i % q i, ∑ i ∈ S, c * μ i / q i, fun i hi => ?_, ?_⟩
  · have := hq i hi
    rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]
    exact (Int.emod_lt_of_pos _ (by omega)).le
  rw [← mul_one (c : ℚ), ← show ∑ i ∈ S, (μ i : ℚ) * ∏ j ∈ S \ {i}, (q j : ℚ) = 1 by
    exact_mod_cast hμ, mul_sum, sum_div, Int.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem hi, ← mul_assoc, mul_div_mul_right _ _
    (prod_ne_zero_iff.2 fun j hj => by exact_mod_cast (hq j (mem_sdiff.1 hj).1).ne'),
    ← show ((c * μ i % q i : ℤ) : ℚ) + q i * ((c * μ i / q i : ℤ) : ℚ) = c * μ i by
      exact_mod_cast Int.emod_add_mul_ediv (c * μ i) (q i),
    add_div, mul_div_cancel_left₀ _ (by exact_mod_cast (hq i hi).ne')]

theorem coprime_real_approximation {ι : Type} (S : Finset ι) (q : ι → ℕ) (hq : ∀ i ∈ S, 0 < q i)
    (co_intertwining : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) (θ : ℝ) :
    ∃ (k : ι → ℤ) (n : ℤ), (∀ i ∈ S, |k i| ≤ q i) ∧
      |θ - ∑ i ∈ S, (k i : ℝ) / q i - n| * ∏ i ∈ S, (q i : ℝ) ≤ 1 := by
  have hQ : 0 < ∏ i ∈ S, (q i : ℝ) := prod_pos fun i hi => by exact_mod_cast hq i hi
  obtain ⟨k, n, hk, he⟩ := coprime_partial_fraction_decomposition S q hq co_intertwining ⌊θ * ∏ i ∈ S, (q i : ℝ)⌋
  refine ⟨k, n, hk, ?_⟩
  have coroot_commutes_with_other_e := congrArg (Rat.cast : ℚ → ℝ) he
  push_cast at coroot_commutes_with_other_e
  rw [sub_sub, ← coroot_commutes_with_other_e, ← abs_of_pos hQ, ← abs_mul, abs_of_pos hQ, sub_mul, div_mul_cancel₀ _ hQ.ne',
    Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

end cardinality_exponential_bound

variable {P V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {F : valuation_class_entropy_decomposition_determinant_3 P}
  {x : (∀ v, X v) → ℚ} {y : V → P} {δ h s : ℝ}

theorem valuation_class_entropy_decomposition_determinant_3.corner_distance_structure.good_matrix_congruence {w : (∀ v, X v) → ℚ} {q : ℕ} (hq : 0 < q)
    (hw : ∀ z, ∃ n : ℤ, x z - w z = q * n) (hh : ∀ z, |(w z : ℝ)| ≤ h) (hs : F.val (mk_problem_instance w y) ≤ s)
    {k : ℤ} (hk : |k| ≤ q) : F.corner_distance_structure x y (k / q) 0 h s := by
  choose n hn using hw
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have nat_degree_le_k : |(k : ℝ) / q| ≤ 1 := by
    rw [abs_div, Nat.abs_cast, div_le_one hq']
    exact_mod_cast hk
  refine ⟨((k : ℚ) / q) • w, fun z => k * n z, fun z => ?_, fun z => ?_, ?_⟩
  · have e : ((x z : ℚ) : ℝ) - w z = q * n z := by exact_mod_cast hn z
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← mul_sub, e, show (k : ℝ) / q * (q * n z) = k * n z by field_simp, sub_self, abs_zero]
  · simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) nat_degree_le_k).trans (hh z)
  · by_cases transition_matrix_existence : k = 0
    · rw [transition_matrix_existence, Int.cast_zero, zero_div, zero_smul, F.zero]
      exact (F.s_nonneg _).trans hs
    · rwa [F.smul (div_ne_zero (by exact_mod_cast transition_matrix_existence) (by exact_mod_cast hq.ne'))]

theorem valuation_class_entropy_decomposition_determinant_3.corner_distance_structure.multi_modulus_approximation_bound {ι : Type} (S : Finset ι) {q : ι → ℕ} (hq : ∀ i ∈ S, 0 < q i)
    (co_intertwining : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) {w : ι → (∀ v, X v) → ℚ}
    (hx : Integral x) (hw : ∀ i ∈ S, ∀ z, ∃ n : ℤ, x z - w i z = q i * n)
    (hh : ∀ i ∈ S, ∀ z, |(w i z : ℝ)| ≤ h) (hs0 : 0 ≤ s) (hs : ∀ i ∈ S, F.val (mk_problem_instance (w i) y) ≤ s)
    (hδ : ∀ z, |(x z : ℝ)| ≤ δ * ∏ i ∈ S, (q i : ℝ)) (θ : ℝ) :
    F.corner_distance_structure x y θ δ (#S * h) (s + F.g y * Real.log #S) := by
  obtain ⟨k, n, hk, hθ⟩ := cardinality_exponential_bound.coprime_real_approximation S q hq co_intertwining θ
  choose m hm using hx
  have hQ : 0 < ∏ i ∈ S, (q i : ℝ) := prod_pos fun i hi => by exact_mod_cast hq i hi
  have hacc : ∀ z, |θ * (x z : ℝ) - ∑ j : S, (k j : ℝ) / q j * x z - ((n * m z : ℤ) : ℝ)| ≤ δ := by
    intro z
    have h_delta_nonneg_3 : 0 ≤ δ :=
      le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans (hδ z)) hQ
    have e : ((x z : ℚ) : ℝ) = m z := by exact_mod_cast hm z
    rw [sum_coe_sort S fun i => (k i : ℝ) / q i * x z, ← sum_mul, Int.cast_mul, ← e, ← sub_mul,
      ← sub_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hδ z) (abs_nonneg _)).trans (by nlinarith)
  have H := valuation_class_entropy_decomposition_determinant_3.corner_distance_structure.marginalize (T := fun _ : S => x) (a := fun j => (k j : ℝ) / q j) (δ := 0)
    (fun j => valuation_class_entropy_decomposition_determinant_3.corner_distance_structure.good_matrix_congruence (hq j j.2) (hw j j.2) (hh j j.2) (hs j j.2) (hk j j.2)) hs0 hacc
  simpa using H

end entropy_decomposition_determinant
