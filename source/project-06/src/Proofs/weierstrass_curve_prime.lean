module
public import Proofs.weierstrass_point_map

@[expose] public section

namespace valuation_height_bounds_3

open Module NumberField IsDedekindDomain

theorem weierstrass_curve_prime_bound (hS : prime_bound_from_scalar_weil_pairing) {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) {p : ℕ} (hp : p.Prime) (hj : IsIntegral ℤ (j_invariant_variant W))
    (h : galois_scalar_action_on_weil_pairing W p) : p ≤ 144 * finrank ℚ K + 1 := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)})
  have hpQ : (p : 𝓞 K) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := by
      rw [← (Ideal.liesOver_iff _ _).mp hQP]
      exact Ideal.subset_span rfl
    simpa using hmem
  have h_log_height_nonneg_2 : Q ≠ ⊥ := by
    rintro rfl
    exact hp.ne_zero (by exact_mod_cast (Ideal.mem_bot.mp hpQ))
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q, hQ.isPrime, h_log_height_nonneg_2⟩
  have boolean_component_weight : v.valuation K (j_invariant_variant W) ≤ 1 := by
    have j_not_in_k : ((⟨j_invariant_variant W, hj⟩ : 𝓞 K) : K) = j_invariant_variant W := rfl
    rw [← j_not_in_k]
    exact v.valuation_le_one (K := K) (⟨j_invariant_variant W, hj⟩ : 𝓞 K)
  exact hS K W p v hΔ hp hpQ boolean_component_weight h

end valuation_height_bounds_3
