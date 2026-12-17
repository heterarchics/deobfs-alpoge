module

public import Proofs.resultant_separation_bounds

@[expose] public section

namespace bounded_height_framework.V.height_bound_roth_theorem

open Finset

private def ceil_half_plus_one (x : ℕ) : ℕ := (x + 3) / 2

private lemma ceil_half_plus_one_pos (x : ℕ) : 1 ≤ ceil_half_plus_one x := by unfold ceil_half_plus_one; omega

private lemma x_leq_twice_ceil_minus_one (x : ℕ) : x ≤ 2 * (ceil_half_plus_one x - 1) := by
  unfold ceil_half_plus_one; omega

private lemma ceil_half_leq_nu {x ν : ℕ} (h : x + 2 ≤ 2 * ν) : ceil_half_plus_one x ≤ ν := by
  unfold ceil_half_plus_one; omega

private lemma sum_minus_one_leq_product {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i, 1 ≤ g i) : ∑ i ∈ s, (g i - 1) + 1 ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨k, hk⟩ : ∃ k, g a = k + 1 := ⟨g a - 1, by have := hg a; omega⟩
    rw [hk, Nat.add_sub_cancel, add_mul, one_mul]
    have hP : 1 ≤ ∏ i ∈ s, g i := by omega
    have := Nat.mul_le_mul_left k hP
    omega

private lemma sum_leq_two_times_product_bound {c n : ℕ} (a : Fin c → ℕ) (h : ∏ j, ceil_half_plus_one (a j) ≤ n) :
    ∑ j, a j ≤ 2 * n := by
  have h1 := sum_minus_one_leq_product univ (fun j => ceil_half_plus_one (a j))
    (fun j => ceil_half_plus_one_pos _)
  calc ∑ j, a j ≤ ∑ j, 2 * (ceil_half_plus_one (a j) - 1) :=
        sum_le_sum fun j _ => x_leq_twice_ceil_minus_one _
    _ = 2 * ∑ j, (ceil_half_plus_one (a j) - 1) := by rw [mul_sum]
    _ ≤ 2 * n := by omega

private lemma leading_exponent_weight_max {x : ℕ} (hx : 1 ≤ x) :
    (1 : ℝ) / (ceil_half_plus_one x : ℝ) ^ 4 ≤ 1 / x - 1 / (x + 1) := by
  have hq : x + 2 ≤ 2 * ceil_half_plus_one x := by unfold ceil_half_plus_one; omega
  have q_ne_zero_x : (x : ℝ) + 2 ≤ 2 * ceil_half_plus_one x := by exact_mod_cast hq
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have z_sub_x_ne_zero : 8 * (x : ℝ) ≤ ((x : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 2)]
  have h2 : 2 * ((x : ℝ) + 1) ≤ ((x : ℝ) + 2) ^ 2 := by nlinarith
  have h4 : 16 * ((x : ℝ) * (x + 1)) ≤ ((x : ℝ) + 2) ^ 4 := by
    have := mul_le_mul z_sub_x_ne_zero h2 (by positivity) (by positivity)
    nlinarith
  have hp : ((x : ℝ) + 2) ^ 4 ≤ (2 * (ceil_half_plus_one x : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) q_ne_zero_x 4
  have log_bound_2 : (x : ℝ) * (x + 1) ≤ (ceil_half_plus_one x : ℝ) ^ 4 := by nlinarith
  have hpos : (0 : ℝ) < x * (x + 1) := by positivity
  rw [show (1 : ℝ) / x - 1 / (x + 1) = 1 / (x * (x + 1)) by field_simp; ring]
  exact one_div_le_one_div_of_le hpos log_bound_2

private lemma partial_sum_inverse_fourth_power_bound (M : ℕ) :
    ∑ x ∈ range (M + 1), (1 : ℝ) / (ceil_half_plus_one x : ℝ) ^ 4 ≤ 2 - 1 / (M + 1) := by
  induction M with
  | zero => norm_num [ceil_half_plus_one]
  | succ M ih =>
    rw [sum_range_succ]
    have := leading_exponent_weight_max (x := M + 1) (by omega)
    push_cast at this ⊢
    linarith

private lemma sum_inverse_fourth_power_leq_two (M : ℕ) :
    ∑ x ∈ range M, (1 : ℝ) / (ceil_half_plus_one x : ℝ) ^ 4 ≤ 2 := by
  rcases M with _ | M
  · simp
  · have := partial_sum_inverse_fourth_power_bound M
    have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith

theorem bounded_exponent_cover_holds : bounded_exponent_cover := by
  intro n c
  classical
  let t : Fin c → Finset ℕ := fun _ => range (2 * n + 1)
  let 𝒜 := (Fintype.piFinset t).filter (fun a => ∏ j, ceil_half_plus_one (a j) ≤ n)
  refine ⟨𝒜, ?_, fun a ha => sum_leq_two_times_product_bound a (mem_filter.1 ha).2, ?_⟩
  · have key : ∀ a ∈ 𝒜, (1 : ℝ) ≤ (n : ℝ) ^ 4 * ∏ j, 1 / (ceil_half_plus_one (a j) : ℝ) ^ 4 := by
      intro a ha
      have hn : ∏ j, ceil_half_plus_one (a j) ≤ n := (mem_filter.1 ha).2
      have h1 : 0 < ∏ j, ceil_half_plus_one (a j) := prod_pos fun j _ => ceil_half_plus_one_pos _
      have hP : (1 : ℝ) ≤ ∏ j, (ceil_half_plus_one (a j) : ℝ) := by exact_mod_cast h1
      have h_find_spec : ∏ j, (ceil_half_plus_one (a j) : ℝ) ≤ n := by exact_mod_cast hn
      have house_pow_le_pow_house : (∏ j, (ceil_half_plus_one (a j) : ℝ)) ^ 4 ≤ (n : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h_find_spec 4
      rw [show ∏ j, 1 / (ceil_half_plus_one (a j) : ℝ) ^ 4 = 1 / (∏ j, (ceil_half_plus_one (a j) : ℝ)) ^ 4 by
        simp [one_div, prod_inv_distrib, prod_pow]]
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact house_pow_le_pow_house
    have hR : (𝒜.card : ℝ) ≤ 2 ^ c * (n : ℝ) ^ 4 := by
      calc (𝒜.card : ℝ) = ∑ a ∈ 𝒜, (1 : ℝ) := by simp
        _ ≤ ∑ a ∈ 𝒜, (n : ℝ) ^ 4 * ∏ j, 1 / (ceil_half_plus_one (a j) : ℝ) ^ 4 := sum_le_sum key
        _ ≤ ∑ a ∈ Fintype.piFinset t, (n : ℝ) ^ 4 * ∏ j, 1 / (ceil_half_plus_one (a j) : ℝ) ^ 4 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (n : ℝ) ^ 4 * ∏ j, ∑ x ∈ t j, 1 / (ceil_half_plus_one x : ℝ) ^ 4 := by
          rw [prod_univ_sum, mul_sum]
        _ ≤ (n : ℝ) ^ 4 * ∏ _j : Fin c, (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
            fun _ _ => sum_inverse_fourth_power_leq_two _) (by positivity)
        _ = 2 ^ c * (n : ℝ) ^ 4 := by simp [mul_comm]
    exact_mod_cast hR
  · intro ν a hν ha
    have hle : ∏ j, ceil_half_plus_one (a j) ≤ n :=
      (prod_le_prod fun j _ => ceil_half_leq_nu (ha j)).trans hν
    have hsum := sum_leq_two_times_product_bound a hle
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_range.2 ?_, hle⟩
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega

end bounded_height_framework.V.height_bound_roth_theorem
