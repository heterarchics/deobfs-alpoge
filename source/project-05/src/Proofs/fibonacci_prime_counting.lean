module
public import Proofs.fibonacci_ratio_bounds

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4 bounded_height_framework.squarefree_gap_density

namespace fibonacci_index_uniqueness

private lemma eq_of_le_and_rev_le {p n n' : ℕ} (hn : 1 ≤ n) (h : prime_exact_fib_divisor p n)
    (h' : prime_exact_fib_divisor p n') (hle : n ≤ n') : n = n' := by
  by_contra kernel_nonzero
  exact h'.2.2.2 n hn (lt_of_le_of_ne hle kernel_nonzero) h.2.1

private lemma fib_index_uniqueness {p n n' : ℕ} (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : prime_exact_fib_divisor p n) (h' : prime_exact_fib_divisor p n') : n = n' := by
  rcases le_total n n' with hle | hle
  · exact eq_of_le_and_rev_le hn h h' hle
  · exact (eq_of_le_and_rev_le hn' h' h hle).symm

private lemma golden_ratio_bounds : 1 < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 ≤ 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma golden_ratio_log_bounds :
    0 < Real.log ((1 + Real.sqrt 5) / 2) ∧ Real.log ((1 + Real.sqrt 5) / 2) ≤ 1 := by
  obtain ⟨h1, h2⟩ := golden_ratio_bounds
  refine ⟨Real.log_pos h1, ?_⟩
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + Real.sqrt 5) / 2)
  linarith

private lemma fib_index_prime_counting_bound {X N : ℕ}
    (hW : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → prime_exact_fib_divisor p n →
      ¬ p ^ 2 ∣ Nat.fib (neighbor_of_five_residue p))
    (hG : golden_ratio_fibonacci_bounds) (hN : ((1 + Real.sqrt 5) / 2) ^ N ≤ (X : ℝ)) :
    {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_exact_fib_divisor p n}.ncard ≤
      {p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (neighbor_of_five_residue p)}.ncard := by
  classical
  let f : ℕ → ℕ := fun n =>
    if h : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_exact_fib_divisor p n then h.choose else 0
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ((Set.finite_Iic X).subset fun p hp => hp.1)
  · rintro n ⟨hn1, hnN, hex⟩
    have hf : f n = hex.choose := dite_eq_left hex
    obtain ⟨hp2, p_ge_five, hpe⟩ := hex.choose_spec
    rw [hf]
    refine ⟨?_, hpe.1, p_ge_five, hW _ _ hp2 p_ge_five hpe⟩
    have hle : hex.choose ≤ Nat.fib n := Nat.le_of_dvd (Nat.fib_pos.mpr hn1) hpe.2.1
    have last_component_2 : (Nat.fib n : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n := (hG n hn1).2
    have house_pow_le_pow_house : ((1 + Real.sqrt 5) / 2) ^ n ≤ ((1 + Real.sqrt 5) / 2) ^ N :=
      pow_le_pow_right₀ golden_ratio_bounds.1.le hnN
    have hcast : (hex.choose : ℝ) ≤ Nat.fib n := by exact_mod_cast hle
    exact_mod_cast (show (hex.choose : ℝ) ≤ X by linarith)
  · rintro n ⟨hn1, -, hex⟩ n' ⟨n1_bound, -, hex'⟩ heq
    have hf : f n = hex.choose := dite_eq_left hex
    have hf' : f n' = hex'.choose := dite_eq_left hex'
    have hpe := hex.choose_spec.2.2
    have h_choose_spec := hex'.choose_spec.2.2
    rw [hf, hf'] at heq
    rw [heq] at hpe
    exact fib_index_uniqueness hn1 n1_bound hpe h_choose_spec

end fibonacci_index_uniqueness

open fibonacci_index_uniqueness in
theorem fibonacci_main_theorem_restated : fibonacci_index_uniqueness := by
  intro N₀ h_factorization_7 hW hG X hX
  obtain ⟨hφ1, hφ2⟩ := golden_ratio_bounds
  obtain ⟨nonvanishing_log_representation, h_log_nonneg_7⟩ := golden_ratio_log_bounds
  have x_le_shift : (2 : ℝ) ^ (N₀ + 2) ≤ X := by exact_mod_cast hX
  have h_pos_x : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) x_le_shift
  have hX1 : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) x_le_shift
  have h_log_x_ge_one : 0 ≤ Real.log X := Real.log_nonneg hX1
  set L := Real.log X / Real.log ((1 + Real.sqrt 5) / 2) with hL
  have n0_le_l : ((N₀ + 2 : ℕ) : ℝ) ≤ L := by
    rw [hL, le_div_iff₀ nonvanishing_log_representation, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    calc ((1 + Real.sqrt 5) / 2) ^ (N₀ + 2) ≤ 2 ^ (N₀ + 2) :=
          pow_le_pow_left₀ (by linarith) hφ2 _
      _ ≤ X := x_le_shift
  push_cast at n0_le_l
  have h_log_discr : Real.log X ≤ L := by
    rw [hL, le_div_iff₀ nonvanishing_log_representation]
    nlinarith
  have h_intro_16 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have h_shift_integrality : L < ⌊L⌋₊ + 1 := Nat.lt_floor_add_one L
  have hN₀ : N₀ ≤ ⌊L⌋₊ := by
    have : (N₀ : ℝ) < ⌊L⌋₊ := by linarith
    exact_mod_cast this.le
  have free_alg_rename : ((1 + Real.sqrt 5) / 2) ^ ⌊L⌋₊ ≤ (X : ℝ) := by
    have h1 : (⌊L⌋₊ : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) ≤ Real.log X :=
      (le_div_iff₀ nonvanishing_log_representation).mp h_intro_16
    rw [← Real.log_pow] at h1
    exact (Real.log_le_log_iff (by positivity) h_pos_x).mp h1
  have hle : ({n : ℕ | 1 ≤ n ∧ n ≤ ⌊L⌋₊ ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_exact_fib_divisor p n}.ncard : ℝ)
      ≤ ({p : ℕ | p ≤ X ∧ p.Prime ∧ p ≠ 5 ∧ ¬ p ^ 2 ∣ Nat.fib (neighbor_of_five_residue p)}.ncard : ℝ) := by
    exact_mod_cast fib_index_prime_counting_bound hW hG free_alg_rename
  have hc := h_factorization_7 _ hN₀
  push_cast
  linarith

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
