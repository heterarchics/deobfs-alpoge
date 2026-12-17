module
public import Proofs.power_divisibility_squarefree

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open Polynomial Finset Real

private lemma squarefree_iff_mulf2 {m : ℕ} (hm : m ≠ 0) :
    k_th_power_free 2 (m : ℤ) ↔ Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  refine ⟨fun h p hp hdvd => h.2 p hp ?_, fun h => ⟨by exact_mod_cast hm, fun p hp hdvd => ?_⟩⟩
  · rw [sq]
    exact_mod_cast hdvd
  · refine h p hp ?_
    rw [sq] at hdvd
    exact_mod_cast hdvd

open scoped Classical in
private lemma count_squarefree_in_interval (N H : ℕ) :
    count_kth_power_divisor_interval X 2 N H = #{m ∈ Ioc N (N + H) | Squarefree m} := by
  unfold count_kth_power_divisor_interval
  symm
  refine Finset.card_nbij' (fun m : ℕ => (m : ℤ)) Int.toNat ?_ ?_ ?_ ?_
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    refine ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, ?_⟩
    rw [eval_X, squarefree_iff_mulf2 (by omega)]
    exact h3
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    have h0 : (0 : ℤ) ≤ m := by omega
    have hcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg h0
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [eval_X, ← hcast, squarefree_iff_mulf2 (by omega)] at h3
    exact h3
  · intro m _
    simp
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm
    exact Int.toNat_of_nonneg (by omega)

theorem main_result_via_chain : singular_series_six_over_pi_squared_chain := by
  intro h_rho_short complex_sign_to_zmod2 η hη δ hδ
  have hsep : ((X : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
    rw [Polynomial.map_X]
    exact separable_X
  obtain ⟨N₀, hN₀⟩ := h_rho_short X hsep 2 le_rfl η hη δ hδ
  refine ⟨N₀, fun N H hN ideal_restriction_norm_bound h_pow_bound_6 => ?_⟩
  have h := hN₀ N H hN ideal_restriction_norm_bound h_pow_bound_6
  rw [count_squarefree_in_interval, show singular_series_density X 2 = 6 / π ^ 2 from complex_sign_to_zmod2] at h
  convert h using 5

end valuation_height_bounds_4
