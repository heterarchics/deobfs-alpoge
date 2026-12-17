module

public import Proofs.valuation_log_sum_conditions

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial UniqueFactorizationMonoid

private theorem card_normalized_factors_le_degree {K : Type*} [Field K] [DecidableEq K]
    {F : K[X]} (hF : F ≠ 0) : (normalizedFactors F).card ≤ F.natDegree := by
  rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hF)),
    natDegree_multiset_prod _ (zero_notMem_normalizedFactors _), ← Multiset.card_map natDegree]
  refine (Multiset.card_nsmul_le_sum (a := 1) fun d hd ↦ ?_).trans' (by simp)
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hd
  exact Irreducible.natDegree_pos (irreducible_of_normalized_factor p hp)

private theorem polynomial_divides_radical_pow_degree {K : Type*} [Field K] [DecidableEq K] {F : K[X]}
    (hF : F ≠ 0) : F ∣ radical F ^ F.natDegree := by
  refine (?_ : F ∣ radical F ^ (normalizedFactors F).card).trans
    (pow_dvd_pow _ (card_normalized_factors_le_degree hF))
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hF (pow_ne_zero _ radical_ne_zero),
    normalizedFactors_pow, Multiset.le_card_smul_iff_subset, ← Multiset.toFinset_subset,
    toFinset_normalizedFactors, toFinset_normalizedFactors, primeFactors_radical]

private theorem radical_is_monic_valuation_height_bounds_5 {K : Type*} [Field K] [DecidableEq K] (F : K[X]) :
    (radical F).Monic := by
  refine monic_prod_of_monic _ _ fun p hp ↦ ?_
  rw [mem_primeFactors] at hp
  rw [← normalize_normalized_factor p hp]
  exact monic_normalize (ne_zero_of_mem_normalizedFactors hp)

theorem opaque_theorem_placeholder : monic_factor_with_nonzero_discriminant := by
  intro f hf total_coeff_degree
  have hφ : Function.Injective (algebraMap ℤ ℚ) := Int.cast_injective
  set G := radical (f.map (algebraMap ℤ ℚ))
  have hG : G.Monic := radical_is_monic_valuation_height_bounds_5 _
  obtain ⟨g, h_g_dominates⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hf (radical_dvd_self (a := _))
  rw [hG.leadingCoeff, C_1, mul_one] at h_g_dominates
  change _ = G at h_g_dominates
  have hg : g.Monic := monic_of_injective hφ (h_g_dominates ▸ hG)
  have hF0 : f.map (algebraMap ℤ ℚ) ≠ 0 := (hf.map _).ne_zero
  have find_spec_prop : 0 < G.natDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    obtain h0 | hu := radical_eq_one_iff.mp (eq_one_of_monic_natDegree_zero hG h)
    · exact hF0 h0
    · have := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_map_eq_of_injective hφ] at this
      lia
  have hres : resultant G (derivative G) G.natDegree (G.natDegree - 1) ≠ 0 := by
    have hsep : G.Separable := PerfectField.separable_iff_squarefree.mpr squarefree_radical
    simpa [natDegree_derivative] using resultant_ne_zero G (derivative G) hsep
  have h_nat_degree_eq : g.natDegree = G.natDegree := by rw [← h_g_dominates, natDegree_map_eq_of_injective hφ]
  refine ⟨g, hg, h_nat_degree_eq ▸ find_spec_prop, fun h0 ↦ hres ?_, ?_, ?_⟩
  · have key := resultant_deriv (f := g) (natDegree_pos_iff_degree_pos.mp (h_nat_degree_eq ▸ find_spec_prop))
    rw [h0, mul_zero] at key
    rw [← h_nat_degree_eq, ← h_g_dominates, derivative_map, resultant_map_map, key, map_zero]
  · exact (map_dvd_map _ hφ hg).mp (h_g_dominates ▸ radical_dvd_self)
  · refine (map_dvd_map _ hφ hf).mp ?_
    rw [Polynomial.map_pow, h_g_dominates, ← natDegree_map_eq_of_injective hφ f]
    exact polynomial_divides_radical_pow_degree hF0

end valuation_height_bounds_4
