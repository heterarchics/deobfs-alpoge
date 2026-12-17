module

public import Proofs.squarefree_counting_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset

private lemma complexity_lower_bound_18_proof (d H b : ℕ) : 18 * (d + 1) * (b + 1) ≤ bound_shifted_d_H_b d H b :=
  Nat.le_add_left _ _

private lemma complexity_lower_bound_sum (d H b : ℕ) :
    bound_base_d_H d H + d ≤ bound_shifted_d_H_b d H b := by
  unfold bound_shifted_d_H_b
  have : d ≤ 18 * (d + 1) * (b + 1) := by nlinarith
  omega

private lemma exponential_bound_via_complexity (K : ℕ → ℕ → ℕ → ℕ) {d H k a b N L : ℕ}
    (hN : aux_with_k_parameter K d H k a b ≤ N) (h_intro_16 : N ≤ L ^ (a + 1)) :
    3 * (b + 1) * 4 ^ (k * bound_shifted_d_H_b d H b) ≤ L := by
  have h : (3 * (b + 1) * 4 ^ (k * bound_shifted_d_H_b d H b)) ^ (a + 1) ≤ L ^ (a + 1) :=
    le_trans (le_trans (Nat.le_add_left _ _) hN) h_intro_16
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero a)).1 h

open scoped Classical in
theorem main_result_27 : main_implication_chain_four_local_density_root_counting := by
  intro h_intro_var_12 h_c_3 h_bilinear_bound_2 K hK f hf H hH k hk a b N L hN h_intro_16 h_shift_integrality
  have z_decomposition := complexity_lower_bound_sum f.natDegree H b
  have degree_bound_shifted := complexity_lower_bound_18_proof f.natDegree H b
  have hper := exponential_bound_via_complexity K hN h_intro_16
  obtain ⟨domain_cond, h_domain⟩ := h_intro_var_12 f hf H hH k hk (bound_shifted_d_H_b f.natDegree H b) z_decomposition
  have h_tl_upper_bound := h_bilinear_bound_2 K hK f hf H hH a b N L (le_trans (Nat.le_add_right _ _) hN) h_intro_16 h_shift_integrality
  have hE := abs_le.1 (h_c_3 f k (bound_shifted_d_H_b f.natDegree H b) N L)
  set z := bound_shifted_d_H_b f.natDegree H b with hz
  set d := f.natDegree with hd
  set P : ℝ := ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (count_divisibility_mod_p_k f (p ^ k) : ℝ) / (p : ℝ) ^ k) with hP
  set c := singular_series_density f k with hc
  have g_norm_bound : (count_kth_power_divisor_interval f k N L : ℝ) ≤
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) := by
    unfold count_kth_power_divisor_interval
    refine Nat.cast_le.2 (card_le_card fun m hm => ?_)
    simp only [mem_filter] at hm ⊢
    exact ⟨hm.1, fun p hp => hm.2.2 p hp.2⟩
  have h_ga_le_as : (#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) ≤ (count_kth_power_divisor_interval f k N L : ℝ) +
      (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) := by
    suffices key : #{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
        ¬ (p : ℤ) ^ k ∣ f.eval m} ≤ #{m ∈ Ioc (N : ℤ) (N + L) | k_th_power_free k (f.eval m)} +
        #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} by
      unfold count_kth_power_divisor_interval
      exact_mod_cast key
    refine le_trans (card_le_card fun m hm => ?_) (card_union_le _ _)
    simp only [mem_filter, mem_union] at hm ⊢
    obtain ⟨h_def_4, subgroup_index_finite⟩ := hm
    by_cases hpf : k_th_power_free k (f.eval m)
    · exact Or.inl ⟨h_def_4, hpf⟩
    · refine Or.inr ⟨h_def_4, ?_⟩
      by_cases h0 : f.eval m = 0
      · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (z + 1)
        exact ⟨p, hpp, hp, by rw [h0]; exact dvd_zero _⟩
      · have : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ^ k ∣ f.eval m := by
          by_contra kernel_nonzero
          push Not at kernel_nonzero
          exact hpf ⟨h0, kernel_nonzero⟩
        obtain ⟨p, hp, h_forall_k_j⟩ := this
        refine ⟨p, hp, ?_, dvd_trans (pow_dvd_pow _ hk) h_forall_k_j⟩
        by_contra hpz
        push Not at hpz
        exact subgroup_index_finite p ⟨mem_range.2 (Nat.lt_succ_of_le hpz), hp⟩ h_forall_k_j
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have l_pos : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have delta_index_periodic : 3 * ((b : ℝ) + 1) * 4 ^ (k * z) ≤ L := by exact_mod_cast hper
  have h4 : (4 : ℝ) ^ (k * z) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h_dbz_bound : 18 * ((d : ℝ) + 1) * ((b : ℝ) + 1) ≤ z := by exact_mod_cast degree_bound_shifted
  have hzpos : (0 : ℝ) < z := lt_of_lt_of_le (by positivity) h_dbz_bound
  have det_nonzero_2 : (d : ℝ) / z * L ≤ (L : ℝ) / (18 * ((b : ℝ) + 1)) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    have : 18 * (d : ℝ) * ((b : ℝ) + 1) ≤ z := by nlinarith
    nlinarith
  have h_poly_times_l_bound : (P - c) * L ≤ (d : ℝ) / z * L := mul_le_mul_of_nonneg_right h_domain l_pos
  have h_mul_nonneg_4 : 0 ≤ (P - c) * L := mul_nonneg domain_cond l_pos
  have eval_rename_sum_inr_eq_aeval_map : (L : ℝ) / (3 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 3 := by
    rw [div_div, mul_comm (3 : ℝ)]
  have h_div_rewrite : (L : ℝ) / (18 * ((b : ℝ) + 1)) = (L : ℝ) / ((b : ℝ) + 1) / 18 := by
    rw [div_div, mul_comm (18 : ℝ)]
  have hLP : (L : ℝ) * P = c * L + (P - c) * L := by ring
  rw [eval_rename_sum_inr_eq_aeval_map] at h4 h_tl_upper_bound
  rw [h_div_rewrite] at det_nonzero_2
  rw [abs_le]
  constructor <;> linarith

end valuation_height_bounds_4.residue_field_derivations
