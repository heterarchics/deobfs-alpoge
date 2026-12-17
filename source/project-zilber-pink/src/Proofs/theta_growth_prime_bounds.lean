module

public import Mathlib

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology

open Chebyshev

theorem theta_growth_lower_bound :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, x ≤ θ (4 * x) - θ x := by
  have h_linear_map : ∀ᶠ y : ℝ in atTop, log y ≤ (1 / 100) * y := by
    filter_upwards [isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 100),
      eventually_ge_atTop (1 : ℝ)] with y hy hy1
    have h0 : 0 ≤ log y := log_nonneg hy1
    simpa [Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y)] using hy
  have hsq : ∀ᶠ y : ℝ in atTop, log y ≤ (1 / 160) * √y := by
    filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1 / 160), eventually_ge_atTop (1 : ℝ)] with y hy hy1
    have h0 : 0 ≤ log y := log_nonneg hy1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _), ← Real.sqrt_eq_rpow] at hy
    exact hy
  have h4 : Tendsto (fun x : ℝ => 4 * x) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have h42 : Tendsto (fun x : ℝ => 4 * x + 2) atTop atTop := tendsto_atTop_add_const_right _ 2 h4
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1
    ((h42.eventually h_linear_map).and ((h4.eventually hsq).and (eventually_ge_atTop (3 : ℝ))))
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨hA, hB, hx3⟩ := hx₀ x hx
  have hlo := theta_ge' (x := 4 * x) (by linarith)
  have hhi := theta_le_log4_mul_x (x := x) (by linarith)
  have log_4_le_3 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two := Real.log_two_lt_d9
  have hs0 : 0 ≤ √(4 * x) := Real.sqrt_nonneg _
  have hss : √(4 * x) * √(4 * x) = 4 * x := Real.mul_self_sqrt (by linarith)
  have hP : √(4 * x) * log (4 * x) ≤ (1 / 160) * (4 * x) := by
    calc √(4 * x) * log (4 * x) ≤ √(4 * x) * ((1 / 160) * √(4 * x)) :=
          mul_le_mul_of_nonneg_left hB hs0
      _ = (1 / 160) * (√(4 * x) * √(4 * x)) := by ring
      _ = (1 / 160) * (4 * x) := by rw [hss]
  rw [log_4_le_3] at hhi
  nlinarith

theorem exists_b_join :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ B : Finset ℕ,
      ∑ p ∈ B with p.Prime, Real.log p ≤ x / 2 →
      ∃ Y ∈ Set.Icc x (4 * x),
        η * x / 20 ≤ ∑ p ∈ Finset.Icc ⌈Y⌉₊ ⌊Y * (1 + η)⌋₊ with (p.Prime ∧ p ∉ B), Real.log p := by
  classical
  obtain ⟨x₁, hx₁⟩ := theta_growth_lower_bound
  refine ⟨max x₁ 1, fun x hx η h_cc_nonzero eta_le_one_2 B hB => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hθ := hx₁ x (le_trans (le_max_left _ _) hx)
  have h_log_nonneg_29 : ∀ p : ℕ, 0 ≤ Real.log p := fun p => Real.log_natCast_nonneg p
  set I := Finset.Ioc ⌊x⌋₊ ⌊4 * x⌋₊ with hI
  set S := I.filter (fun p => p.Prime ∧ p ∉ B) with hS
  have cl_plus_aj_bound : θ (4 * x) - θ x = ∑ p ∈ I with p.Prime, Real.log p := by
    have hle : ⌊x⌋₊ ≤ ⌊4 * x⌋₊ := Nat.floor_le_floor (by linarith)
    rw [theta, theta, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le ⌊x⌋₊) hle]
    ring
  have hsplit : ∑ p ∈ I with p.Prime, Real.log p =
      ∑ p ∈ S, Real.log p + ∑ p ∈ I with (p.Prime ∧ p ∈ B), Real.log p := by
    rw [hS, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> by_cases hb : p ∈ B <;> simp [hp, hb]
  have ht_result : ∑ p ∈ I with (p.Prime ∧ p ∈ B), Real.log p ≤ ∑ p ∈ B with p.Prime, Real.log p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => h_log_nonneg_29 p)
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.2.2, hp.2.1⟩
  have h_last_18 : x / 2 ≤ ∑ p ∈ S, Real.log p := by linarith
  have v_eta_prime : 1 < 1 + η := by linarith
  have hex : ∃ n : ℕ, 4 ≤ (1 + η) ^ n :=
    (pow_unbounded_of_one_lt 4 v_eta_prime).imp fun _ h => h.le
  obtain ⟨J, left_kernel_of_one_minus_eps, h_j_prop, h_j_le_integral⟩ : ∃ J : ℕ, 4 ≤ (1 + η) ^ J ∧ (∀ j < J, (1 + η) ^ j < 4) ∧
      (J : ℝ) ≤ 4 / η := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => lt_of_not_ge (Nat.find_min hex hj), ?_⟩
    have hn : 4 ≤ (1 + η) ^ ⌈3 / η⌉₊ := by
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ η) ⌈3 / η⌉₊
      have h3 : 3 / η ≤ (⌈3 / η⌉₊ : ℝ) := Nat.le_ceil _
      have h_g3_fixed : 3 ≤ (⌈3 / η⌉₊ : ℝ) * η := by rwa [div_le_iff₀ h_cc_nonzero] at h3
      linarith
    have height_sum_bound_6 : (Nat.find hex : ℝ) ≤ ⌈3 / η⌉₊ := by exact_mod_cast Nat.find_min' hex hn
    have hc : (⌈3 / η⌉₊ : ℝ) < 3 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ 1 / η := by rw [le_div_iff₀ h_cc_nonzero]; linarith
    have h4 : 4 / η = 3 / η + 1 / η := by ring
    linarith
  have h_pos_2 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · rw [h, pow_zero] at left_kernel_of_one_minus_eps; norm_num at left_kernel_of_one_minus_eps
    · exact h
  let W : ℕ → Finset ℕ := fun j =>
    (Finset.Icc ⌈x * (1 + η) ^ j⌉₊ ⌊x * (1 + η) ^ j * (1 + η)⌋₊).filter (fun p => p.Prime ∧ p ∉ B)
  have hcov : ∀ p ∈ S, ∃ j ∈ Finset.range J, p ∈ W j := by
    intro p hp
    rw [hS, Finset.mem_filter, hI, Finset.mem_Ioc] at hp
    obtain ⟨⟨hp1, hp2⟩, hpr, h_not_in_ball⟩ := hp
    have hxp : x < p := (Nat.floor_lt hx0).1 hp1
    have nonneg_eight_m0 : (p : ℝ) ≤ 4 * x := (Nat.le_floor_iff (by linarith)).1 hp2
    have exists_power_bound_2 : ∃ k : ℕ, (p : ℝ) ≤ x * (1 + η) ^ (k + 1) := by
      refine ⟨J - 1, ?_⟩
      rw [Nat.sub_add_cancel h_pos_2]
      nlinarith
    refine ⟨Nat.find exists_power_bound_2, ?_, ?_⟩
    · have h1 := Nat.find_min' exists_power_bound_2 (m := J - 1) (by rw [Nat.sub_add_cancel h_pos_2]; nlinarith)
      rw [Finset.mem_range]
      omega
    · have bound_monotone_exponent := Nat.find_spec exists_power_bound_2
      have hlo : x * (1 + η) ^ Nat.find exists_power_bound_2 ≤ p := by
        rcases Nat.eq_zero_or_pos (Nat.find exists_power_bound_2) with h0 | h0
        · rw [h0, pow_zero, mul_one]; exact hxp.le
        · have hm := Nat.find_min exists_power_bound_2 (m := Nat.find exists_power_bound_2 - 1) (by omega)
          rw [Nat.sub_add_cancel h0] at hm
          exact (lt_of_not_ge hm).le
      simp only [W, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Nat.ceil_le.2 hlo, (Nat.le_floor_iff (by positivity)).2 ?_⟩, hpr, h_not_in_ball⟩
      rw [pow_succ, ← mul_assoc] at bound_monotone_exponent
      exact bound_monotone_exponent
  have hcover : ∑ p ∈ S, Real.log p ≤ ∑ j ∈ Finset.range J, ∑ p ∈ W j, Real.log p := by
    calc ∑ p ∈ S, Real.log p
        ≤ ∑ p ∈ S, ∑ j ∈ Finset.range J, (if p ∈ W j then Real.log p else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨j, hj, hpj⟩ := hcov p hp
          have hs := Finset.single_le_sum (f := fun j => if p ∈ W j then Real.log (p : ℝ) else 0)
            (fun i _ => by split_ifs <;> [exact h_log_nonneg_29 p; exact le_refl 0]) hj
          simpa [hpj] using hs
      _ = ∑ j ∈ Finset.range J, ∑ p ∈ S, (if p ∈ W j then Real.log p else 0) := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range J, ∑ p ∈ W j, Real.log p := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.1 hp).2)
            (fun p _ _ => h_log_nonneg_29 p)
  by_contra hcon
  push Not at hcon
  have hlt : ∀ j ∈ Finset.range J, ∑ p ∈ W j, Real.log p < η * x / 20 := by
    intro j hj
    have hj' : j < J := Finset.mem_range.1 hj
    have h_r_bound_le_qy : x ≤ x * (1 + η) ^ j := le_mul_of_one_le_right hx0 (one_le_pow₀ v_eta_prime.le)
    have h_bound_plus_kappa : x * (1 + η) ^ j ≤ 4 * x := by nlinarith [h_j_prop j hj']
    exact hcon _ ⟨h_r_bound_le_qy, h_bound_plus_kappa⟩
  have hsum := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 h_pos_2.ne') hlt
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hJx : (J : ℝ) * (η * x / 20) ≤ x / 5 := by
    calc (J : ℝ) * (η * x / 20) ≤ (4 / η) * (η * x / 20) :=
          mul_le_mul_of_nonneg_right h_j_le_integral (by positivity)
      _ = x / 5 := by field_simp; ring
  linarith

end additive_combinatorics_sieve
