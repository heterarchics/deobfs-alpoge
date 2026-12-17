module
public import Proofs.squarefree_counting_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset

private lemma helper_lower_bound_one (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) :
    1 ≤ specialized_bound_at_zero K d H k := by
  unfold specialized_bound_at_zero aux_with_k_parameter aux_power_sum_bound
  omega

private lemma reciprocal_inequality {T : ℝ} (hT : 0 < T) :
    1 / (4 * T + 1) < 1 / (2 * T) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

open scoped Classical in
theorem main_implication_chain_six_local_density_root_counting_2 : main_implication_chain_six_local_density_root_counting_3 := by
  intro h_rho_short h_diff_determinant K hK f hf H hH k hk hloc N hN
  set T : ℝ := 4 ^ (k * shifted_dimension_bound f.natDegree H) with ht_def
  have hT : 0 < T := by positivity
  have hN1 : 1 ≤ N := (helper_lower_bound_one K _ _ _).trans hN
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN1
  have hbound := h_rho_short K hK f hf H hH k hk 0 (4 * 4 ^ (k * shifted_dimension_bound f.natDegree H)) N N
    hN (by simp) le_rfl
  have hc : 1 / (2 * T) ≤ singular_series_density f k := by
    have := h_diff_determinant f hf H hH k hk hloc
    simpa [epsilon_bound_local_density_root_counting, ht_def] using this
  have hb : ((4 * 4 ^ (k * shifted_dimension_bound f.natDegree H) : ℕ) : ℝ) + 1 = 4 * T + 1 := by
    push_cast [ht_def]; ring
  rw [hb] at hbound
  have ideal_restriction_norm_bound := (abs_le.mp hbound).1
  have sieve_nonzero_cond := reciprocal_inequality hT
  have hpos : (0 : ℝ) < count_kth_power_divisor_interval f k N N := by
    have h1 : (N : ℝ) / (4 * T + 1) = N * (1 / (4 * T + 1)) := by ring
    rw [h1] at ideal_restriction_norm_bound
    nlinarith
  have hcard : 0 < count_kth_power_divisor_interval f k N N := by exact_mod_cast hpos
  unfold count_kth_power_divisor_interval at hcard
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  exact ⟨m, hm.1.1, by linarith [hm.1.2], hm.2⟩

end valuation_height_bounds_4.residue_field_derivations
