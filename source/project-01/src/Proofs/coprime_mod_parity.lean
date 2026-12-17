module
public import Proofs.cyclotomic_twisted_eval

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations

private theorem coprime_mod4_odd {k M : ℕ} (h_matroid_closure_2 : 4 ∣ M) (hk : Nat.Coprime k M) :
    k % 2 = 1 := by
  have h2 : Nat.Coprime k 2 := Nat.Coprime.coprime_dvd_right (dvd_trans (by norm_num) h_matroid_closure_2) hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have hg : Nat.gcd k 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.Coprime] at h2
    omega
  · exact h

private theorem mod_mul_div_parity_for_odd_k {M k b : ℕ} (h_matroid_closure_2 : 4 ∣ M) (hM : 0 < M) (hk : k % 2 = 1)
    (hb : M ∣ 4 * b) : M ∣ 4 * (k * b % M) ∧ 4 * (k * b % M) / M % 2 = 4 * b / M % 2 := by
  obtain ⟨m, rfl⟩ := h_matroid_closure_2
  have hm : 0 < m := by omega
  obtain ⟨t, rfl⟩ : m ∣ b := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 4)).mp hb
  have h1 : k * (m * t) % (4 * m) = m * (k * t % 4) := by
    rw [show k * (m * t) = m * (k * t) by ring, show 4 * m = m * 4 by ring, Nat.mul_mod_mul_left]
  have h2 : 4 * (m * (k * t % 4)) / (4 * m) = k * t % 4 := by
    rw [show 4 * (m * (k * t % 4)) = 4 * m * (k * t % 4) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  have h3 : 4 * (m * t) / (4 * m) = t := by
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  rw [h1]
  refine ⟨⟨k * t % 4, by ring⟩, ?_⟩
  rw [h2, h3, Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4), Nat.mul_mod, hk, one_mul, Nat.mod_mod]

private theorem odd_k_preserves_predicate_and_measure {g M k : ℕ} (hM : 0 < M) (h_matroid_closure_2 : 4 ∣ M) (hk : k % 2 = 1)
    (c : derivation_rank_kernel_structure g M) (hc : divisibility_condition_gaussian_theta_transformations M c) :
    divisibility_condition_gaussian_theta_transformations M (cone_element_scalar_mult hM k c) ∧
      mod2_reduction M (cone_element_scalar_mult hM k c) = mod2_reduction M c := by
  refine ⟨fun j => ⟨(hc j).1, (mod_mul_div_parity_for_odd_k h_matroid_closure_2 hM hk (hc j).2).1⟩, ?_⟩
  exact Prod.ext rfl (funext fun j => (mod_mul_div_parity_for_odd_k h_matroid_closure_2 hM hk (hc j).2).2)

theorem finset_preservation_under_sigma_permutation : finset_preservation_under_sigma := by
  intro g M hM k h_matroid_closure_2 hk σ hσ T hT
  obtain ⟨hq, hbij⟩ := hT
  have hodd := coprime_mod4_odd h_matroid_closure_2 hk
  have key : ∀ c ∈ T, divisibility_condition_gaussian_theta_transformations M (σ c) ∧ mod2_reduction M (σ c) = mod2_reduction M c := by
    intro c hc
    rw [hσ c]
    exact odd_k_preserves_predicate_and_measure hM h_matroid_closure_2 hodd c (hq c hc)
  refine ⟨?_, ?_⟩
  · intro d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hd
    exact (key c hc).1
  · rw [Finset.coe_map, Equiv.coe_toEmbedding]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      rw [(key c hc).2]
      exact hbij.mapsTo hc
    · rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ h
      rw [(key c hc).2, (key d hd).2] at h
      rw [hbij.injOn hc hd h]
    · intro e he
      obtain ⟨c, hc, rfl⟩ := hbij.surjOn he
      exact ⟨σ c, ⟨c, hc, rfl⟩, (key c hc).2⟩

end bounded_height_framework_2.gaussian_theta_transformations
