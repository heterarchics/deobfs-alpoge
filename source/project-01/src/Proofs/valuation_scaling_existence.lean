import Proofs.valuation_module_props

open KaehlerDifferential

namespace bounded_height_framework_2.schneider_transcendence_height.valuation_module_galois

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem valuation_scaling_existence_valuation_module_galois {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E] (O : ValuationSubring E)
    {y : E} (hy : y ≠ 0) : ∃ (e : ℕ) (a b : K), 0 < e ∧ a ≠ 0 ∧ b ≠ 0 ∧
      O.valuation (algebraMap K E b * y ^ e) = O.valuation (algebraMap K E a) := by
  classical
  set v := O.valuation
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  set P := minpoly K y
  have h_nat_degree_bound_3 : P.Monic := minpoly.monic hint
  set n := P.natDegree
  set t : ℕ → E := fun i => algebraMap K E (P.coeff i) * y ^ i with ht
  have hsum : ∑ i ∈ Finset.range (n + 1), t i = 0 := by
    have h0 := minpoly.aeval K y
    rw [Polynomial.aeval_eq_sum_range] at h0
    simpa [ht, Algebra.smul_def] using h0
  obtain ⟨i, hi, h_max_image⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun j => v (t j))
    ⟨n, Finset.self_mem_range_succ n⟩
  have alternative_bound_from_bundle_holds : v (t n) ≠ 0 := by
    have hc : P.coeff n = 1 := h_nat_degree_bound_3.coeff_natDegree
    simp [ht, hc, hy]
  have hti : v (t i) ≠ 0 := by
    intro h0
    have := h_max_image n (Finset.self_mem_range_succ n)
    exact alternative_bound_from_bundle_holds (le_antisymm (h0 ▸ this) zero_le)
  have hj : ∃ j ∈ Finset.range (n + 1), j ≠ i ∧ v (t j) = v (t i) := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    have hlt : ∀ j ∈ (Finset.range (n + 1)).erase i, v (t j) < v (t i) := by
      intro j hj
      obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
      exact lt_of_le_of_ne (h_max_image j hjs) (kernel_nonzero j hjs hji)
    have h_prod_bound := v.map_sum_lt hti hlt
    have cubic_diophantine_bound_for_helper_fn : v (t i + ∑ j ∈ (Finset.range (n + 1)).erase i, t j) = v (t i) :=
      v.map_add_eq_of_lt_left h_prod_bound
    rw [Finset.add_sum_erase _ _ hi, hsum, map_zero] at cubic_diophantine_bound_for_helper_fn
    exact hti cubic_diophantine_bound_for_helper_fn.symm
  obtain ⟨j, -, hji, h_j_bound_2⟩ := hj
  have hcoeff : ∀ m, v (t m) ≠ 0 → P.coeff m ≠ 0 := by
    intro m hm hc
    apply hm
    simp [ht, hc]
  have hvy : ∀ m : ℕ, v (y ^ m) ≠ 0 := fun m => by simp [hy]
  have key : ∀ p q : ℕ, p < q → v (t p) = v (t q) → v (t p) ≠ 0 →
      ∃ (e : ℕ) (a b : K), 0 < e ∧ a ≠ 0 ∧ b ≠ 0 ∧
        v (algebraMap K E b * y ^ e) = v (algebraMap K E a) := by
    intro p q hpq complex_sign_to_zmod2 hp
    refine ⟨q - p, P.coeff p, P.coeff q, Nat.sub_pos_of_lt hpq, hcoeff p hp,
      hcoeff q (complex_sign_to_zmod2 ▸ hp), ?_⟩
    apply mul_right_cancel₀ (hvy p)
    rw [← map_mul, ← map_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hpq.le]
    exact complex_sign_to_zmod2.symm
  rcases lt_or_gt_of_ne hji with h | h
  · exact key j i h h_j_bound_2 (h_j_bound_2 ▸ hti)
  · exact key i j h h_j_bound_2.symm hti

end bounded_height_framework_2.schneider_transcendence_height.valuation_module_galois
