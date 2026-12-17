import Proofs.valuation_wronskian_implications

noncomputable section

open MvPolynomial

namespace bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties

theorem valuation_subring_dichotomy {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) :
    (∃ n : ℕ, O.valuation ((n + 2 : ℕ) : K) < 1) ∨ ∀ a : k, algebraMap k K a ∈ O := by
  classical
  by_cases h : ∃ n : ℕ, O.valuation ((n + 2 : ℕ) : K) < 1
  · exact Or.inl h
  right
  push Not at h
  have logHeight_nat_bound : ∀ m : ℕ, 0 < m → O.valuation (m : K) = 1 := by
    intro m hm
    obtain _ | _ | n := m
    · omega
    · simp
    · exact le_antisymm ((O.valuation_le_one_iff _).mpr (natCast_mem O _)) (h n)
  have log_height_rational_bound : ∀ q : ℚ, algebraMap k K (algebraMap ℚ k q) ∈ O := by
    intro q
    rw [eq_ratCast, map_ratCast, Rat.cast_def, div_eq_mul_inv]
    refine mul_mem (intCast_mem O _) ((O.valuation_le_one_iff _).mp ?_)
    rw [map_inv₀, logHeight_nat_bound _ q.pos, inv_one]
  intro a
  let ψ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O log_height_rational_bound
  have hint : IsIntegral O (algebraMap k K a) :=
    IsIntegral.map_of_comp_eq ψ (algebraMap k K) (by ext q; rfl) (Algebra.IsIntegral.isIntegral a)
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).mp hint
  rw [← hy]
  exact y.2

variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F) {a b : K}

theorem val_agrees_with_phi_height_bound_roth_theorem_2 (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, ha]

theorem valuation_val_mul (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (mul_mem ha hb), val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z hb, ← map_mul]
  rfl

theorem val_add_height_bound_valuation_framework (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (add_mem ha hb), val_agrees_with_phi_height_bound_roth_theorem_2 z ha, val_agrees_with_phi_height_bound_roth_theorem_2 z hb, ← map_add]
  rfl

theorem ring_hom_preserves_one_discriminant_height_main : z.val 1 = 1 := by
  rw [val_agrees_with_phi_height_bound_roth_theorem_2 z (one_mem _)]
  exact map_one z.φ

theorem ring_hom_preserves_pow_discriminant_height_main (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => simp only [pow_zero, ring_hom_preserves_one_discriminant_height_main]
  | succ n ih => rw [pow_succ, valuation_val_mul z (pow_mem ha n) ha, ih, pow_succ]

theorem val_inverse (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) : z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h
  · rw [inv_zero, val_agrees_with_phi_height_bound_roth_theorem_2 z (zero_mem _), show z.φ ⟨0, zero_mem _⟩ = 0 from map_zero z.φ, inv_zero]
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← valuation_val_mul z ha ha', mul_inv_cancel₀ h, ring_hom_preserves_one_discriminant_height_main]

theorem ring_hom_invertible_nonzero (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h : a ≠ 0) : z.val a ≠ 0 := by
  intro h0
  have h1 := valuation_val_mul z ha ha'
  rw [mul_inv_cancel₀ h, ring_hom_preserves_one_discriminant_height_main, h0, zero_mul] at h1
  exact one_ne_zero h1

theorem embedding_commutes_with_rational_function (ha : a ∈ z.A) (hb : b ∈ z.A) (hb' : b⁻¹ ∈ z.A) : z.val (a / b) = z.val a / z.val b := by
  rw [div_eq_mul_inv, valuation_val_mul z ha hb', val_inverse z hb hb', div_eq_mul_inv]

variable {k : Type} [Field k] [Algebra k K] [Algebra k F]

theorem algebraMap_mem_A (hk : ∀ c : k, z.val (algebraMap k K c) = algebraMap k F c) (c : k) :
    algebraMap k K c ∈ z.A := by
  by_cases hc : c = 0
  · rw [hc, map_zero]
    exact zero_mem _
  by_contra hm
  have h := hk c
  simp only [bounded_height_framework.V.pointed_stalk_hom.val, hm, dite_false] at h
  exact (map_ne_zero (algebraMap k F)).mpr hc h.symm

theorem valuation_aeval_commutes_parametrized_height_bounds_2 {σ : Type} (hk : ∀ c : k, z.val (algebraMap k K c) = algebraMap k F c) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ k) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact ⟨algebraMap_mem_A z hk c, hk c⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [val_add_height_bound_valuation_framework z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [valuation_val_mul z hp.1 (hx i), hp.2]⟩

end bounded_height_framework.schneider_transcendence_height.valuation_ring_hom_properties
