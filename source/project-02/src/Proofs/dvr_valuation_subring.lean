import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_subring_main

theorem discrete_valuation_values_powers {K : Type} [Field K] (Q : ValuationSubring K) [IsDiscreteValuationRing Q] :
    ∃ γ, ∀ x : K, x ∈ Q → x ≠ 0 → ∃ n : ℕ, Q.valuation x = γ ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Q
  refine ⟨Q.valuation (ϖ : K), fun x hx hx0 => ?_⟩
  have kernel_nonzero : (⟨x, hx⟩ : Q) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible kernel_nonzero hϖ
  refine ⟨n, ?_⟩
  have hx' : x = ((u : Q) : K) * (ϖ : K) ^ n := by
    have := congrArg Subtype.val hu
    simpa using this
  rw [hx', map_mul, map_pow, Q.valuation_unit, one_mul]

theorem valuation_outside_ring_power_relation {K : Type} [Field K] (Q : ValuationSubring K) [IsDiscreteValuationRing Q]
    (τ z : K) (hτ : τ ∈ Q) (g_nonzero_tau : τ ≠ 0) (hz : z ∉ Q) :
    ∃ p t : ℕ, 0 < p ∧ Q.valuation z ^ t = (Q.valuation τ ^ p)⁻¹ := by
  obtain ⟨γ, hγ⟩ := discrete_valuation_values_powers Q
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    exact hz Q.zero_mem
  have hzi : z⁻¹ ∈ Q := (Q.mem_or_inv_mem z).resolve_left hz
  obtain ⟨a, ha⟩ := hγ z⁻¹ hzi (inv_ne_zero norm_nonneg_z)
  obtain ⟨b, hb⟩ := hγ τ hτ g_nonzero_tau
  rw [map_inv₀] at ha
  have hva : Q.valuation z = (γ ^ a)⁻¹ := by rw [← ha, inv_inv]
  refine ⟨a, b, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      apply hz
      rw [← Q.valuation_le_one_iff, hva, h, pow_zero, inv_one]
    · exact h
  · rw [hva, hb, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

end valuation_subring_main

theorem valuation_subring_main : prop_k_transcendental_degree_bound_implication := by
  intro hE h_last_4 intro_hyp hPl h_identity_fixes_period h_extra_79 k K _ _ _ _ h_prob h_le_hi τ S hD hS
  have h_pl_apply := hPl k K h_prob
  have h_germ_extension_or := h_identity_fixes_period k K h_prob h_le_hi
  have valuation_lt_one_iff_2 : ∀ Q ∈ S, Q.valuation (τ Q) < 1 := fun Q hQ => ((hD.2 Q (hD.1 Q hQ)).2.2).2 hQ
  have cons_le_sum_pairs : ∀ Q : ValuationSubring K, Over k Q → Q.valuation (τ Q) ≠ 0 :=
    fun Q hQ => (Valuation.ne_zero_iff _).2 (hD.2 Q hQ).1
  have hgt : ∀ Q ∈ S, ∀ e : ℕ, 0 < e → 1 < (Q.valuation (τ Q) ^ e)⁻¹ := by
    intro Q hQ e he
    have h0 : Q.valuation (τ Q) ^ e ≠ 0 := pow_ne_zero _ (cons_le_sum_pairs Q (hD.1 Q hQ))
    rw [one_lt_inv₀ (zero_lt_iff.2 h0)]
    exact pow_lt_one₀ zero_le (valuation_lt_one_iff_2 Q hQ) he.ne'
  have h_boundary_centers : ∀ Q ∈ S, Q ≠ ⊤ := by
    rintro Q hQ rfl
    have h1 : (⊤ : ValuationSubring K).valuation (τ ⊤ ^ 1)⁻¹ ≤ 1 :=
      ((⊤ : ValuationSubring K).valuation_le_one_iff _).2 (ValuationSubring.mem_top _)
    rw [map_inv₀] at h1
    exact absurd h1 (not_le.2 (hgt ⊤ hQ 1 Nat.one_pos |>.trans_eq (by rw [map_pow])))
  have key : ∀ Q, ∃ (z : K) (p t : ℕ), Q ∈ S → 0 < p ∧ z ∉ Q ∧
      (∀ Q', Over k Q' → Q' ≠ Q → z ∈ Q') ∧
      Q.valuation z ^ t = (Q.valuation (τ Q) ^ p)⁻¹ := by
    intro Q
    by_cases hQ : Q ∈ S
    · have h_q_bound_4 := hD.1 Q hQ
      obtain ⟨g_nonzero_tau, h_tau_9, -⟩ := hD.2 Q h_q_bound_4
      have := ((h_pl_apply.2.2.2 Q h_q_bound_4).1 (h_boundary_centers Q hQ)).1
      obtain ⟨z, hz, hz'⟩ := h_germ_extension_or Q h_q_bound_4 (h_boundary_centers Q hQ)
      obtain ⟨p, t, hp, h⟩ := valuation_subring_main.valuation_outside_ring_power_relation Q (τ Q) z h_tau_9 g_nonzero_tau hz
      exact ⟨z, p, t, fun _ => ⟨hp, hz, fun Q' hO kernel_nonzero => hz' Q' kernel_nonzero hO, h⟩⟩
    · exact ⟨0, 0, 0, fun h => (hQ h).elim⟩
  choose z p t key_choice using key
  classical
  set e := ∏ Q ∈ S, p Q with he
  have h_exp_pos : 0 < e := Finset.prod_pos fun Q hQ => (key_choice Q hQ).1
  set n : ValuationSubring K → ℕ := fun Q => e / p Q * t Q with hn
  set y := ∑ Q ∈ S, z Q ^ n Q with hy
  have hyS : ∀ Q ∈ S, Q.valuation y = (Q.valuation (τ Q) ^ e)⁻¹ := by
    intro Q hQ
    obtain ⟨-, -, -, frame_derivative_formula⟩ := key_choice Q hQ
    have h_z_eq_neg_sum : Q.valuation (z Q ^ n Q) = (Q.valuation (τ Q) ^ e)⁻¹ := by
      rw [map_pow]
      show Q.valuation (z Q) ^ (e / p Q * t Q) = _
      rw [mul_comm, pow_mul, frame_derivative_formula, inv_pow, ← pow_mul,
        Nat.mul_div_cancel' (Finset.dvd_prod_of_mem p hQ)]
    have h_prod_bound : Q.valuation (∑ Q' ∈ S.erase Q, z Q' ^ n Q') ≤ 1 := by
      rw [Q.valuation_le_one_iff]
      exact sum_mem fun Q' hQ' => pow_mem ((key_choice Q' (Finset.mem_of_mem_erase hQ')).2.2.1 Q
        (hD.1 Q hQ) (Finset.ne_of_mem_erase hQ').symm) _
    rw [hy, ← Finset.add_sum_erase S _ hQ,
      Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt h_prod_bound (h_z_eq_neg_sum ▸ hgt Q hQ e h_exp_pos)), h_z_eq_neg_sum]
  have h_key_input : ∀ W : ValuationSubring K, Over k W → W ∉ S → y ∈ W := fun W hW h_tau_3 =>
    sum_mem fun Q hQ => pow_mem ((key_choice Q hQ).2.2.1 W hW fun h => h_tau_3 (h ▸ hQ)) _
  obtain ⟨Q₀, prod_monic⟩ := hS
  have hyT : Transcendental k y := by
    intro halg
    have hy0 : y ∈ Q₀ := (h_pl_apply.2.1 y).2 halg Q₀ (hD.1 Q₀ prod_monic)
    rw [← Q₀.valuation_le_one_iff, hyS Q₀ prod_monic] at hy0
    exact absurd hy0 (not_le.2 (hgt Q₀ prod_monic e h_exp_pos))
  have h_inner_bound_3 := (intro_hyp k K h_prob y hyT).2.2.2.1
  have h_integral_pair_eq : ∀ m, integral_submodule_height_bound_conjectures_3 k y m = valuation_power_stabilizer k τ (e * m) := by
    intro m
    have hiff : ∀ f, f ∈ integral_submodule_height_bound_conjectures_3 k y m ↔ ∀ Q, Over k Q → τ Q ^ (e * m) * f ∈ Q := by
      intro f
      rw [h_inner_bound_3]
      refine forall_congr' fun W => imp_congr_right fun hW => ?_
      rw [← W.valuation_le_one_iff, map_mul, map_pow]
      by_cases h_tau_3 : W ∈ S
      · rw [hyS W h_tau_3, max_eq_right (hgt W h_tau_3 e h_exp_pos).le, inv_pow, ← pow_mul]
        have hpos : 0 < W.valuation (τ W) ^ (e * m) := zero_lt_iff.2 (pow_ne_zero _ (cons_le_sum_pairs W hW))
        rw [show (W.valuation (τ W) ^ (e * m))⁻¹ = (W.valuation (τ W) ^ (e * m))⁻¹ * 1 from
          (mul_one _).symm, le_inv_mul_iff₀ hpos]
      · have hle : W.valuation y ≤ 1 := (W.valuation_le_one_iff _).2 (h_key_input W hW h_tau_3)
        have hτ1 : W.valuation (τ W) = 1 := by
          obtain ⟨-, tau_le_bound, h_matrix_product_2⟩ := hD.2 W hW
          exact le_antisymm ((W.valuation_le_one_iff _).2 tau_le_bound)
            (not_lt.1 fun h => h_tau_3 (h_matrix_product_2.1 h))
        rw [max_eq_left hle, hτ1, one_pow, one_pow, one_mul]
    apply le_antisymm
    · intro f hf
      exact Submodule.subset_span ((hiff f).1 hf)
    · rw [valuation_power_stabilizer, Submodule.span_le]
      intro f hf
      exact (hiff f).2 hf
  obtain ⟨c₁, hc₁⟩ := h_extra_79 k K h_prob
  have hfin := (h_last_4 k K h_prob).1 y hyT
  obtain ⟨c₂, hc₂⟩ := hE.slope k K y hyT hfin
  refine ⟨e, y, h_exp_pos, hyT, ?_, h_integral_pair_eq⟩
  by_contra hlt
  rw [not_le] at hlt
  set N := Module.finrank (IntermediateField.adjoin k {y}) K
  set D := ∑ Q ∈ S, finrank_quotient_I_eq_a k Q (τ Q)
  set m := c₁ + c₂.toNat + 1 with hm
  have hA := (abs_le.1 (hc₂ m)).1
  have hB := (hc₁ τ S (e * m) hD).2
  rw [← h_integral_pair_eq m] at hB
  have hC : (e * D + 1 : ℤ) ≤ N := by exact_mod_cast hlt
  have hB' : (Module.finrank k (integral_submodule_height_bound_conjectures_3 k y m) : ℤ) ≤ c₁ + (e * m : ℕ) * D := by
    exact_mod_cast hB
  have hc : c₂ ≤ (c₂.toNat : ℤ) := Int.self_le_toNat c₂
  have hm' : (m : ℤ) = c₁ + c₂.toNat + 1 := by rw [hm]; push_cast; ring
  have hmN : (m : ℤ) * (e * D + 1) ≤ m * N := mul_le_mul_of_nonneg_left hC (by positivity)
  push_cast at hB' hA
  nlinarith

end bounded_height_framework.smooth_proper_integral_curve
