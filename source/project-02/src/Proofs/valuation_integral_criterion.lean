import Proofs.valuation_ring_integral_order

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable {j : K →ₐ[k] k⸨X⸩} {y : K}

theorem integral_iff_adjoin_integral (hy : field_membership_via_valuation_subring j y) (h : (j y).order < 0) (f : K) :
    field_membership_via_valuation_subring j f ↔ IsIntegral (Algebra.adjoin k {y}) f := by
  rw [integral_iff_valuation_subring_membership_valuation_order_and_truncation]
  exact ⟨fun hf P hP h_y_exists_8 => hf P hP ⟨y, h_y_exists_8, h⟩, fun hf P hP hz => hf P hP (hy P hP hz)⟩

theorem integral_adjoin_inverse_criterion (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) →
    ∀ y, 0 ≤ (j y).order → y ∈ P) (h : (j y).order < 0) {f : K} (hf : field_membership_via_valuation_subring j f) (m : ℕ) :
    IsIntegral (Algebra.adjoin k {y⁻¹}) (f / y ^ m) ↔ m * (j y).order ≤ (j f).order := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have key : 0 ≤ (j (f / y ^ m)).order ↔ m * (j y).order ≤ (j f).order := by
    rcases eq_or_ne f 0 with rfl | h0
    · simpa using mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h.le
    · rw [div_eq_mul_inv, order_multiplicative_valuation_ring_integral_closure j h0 (inv_ne_zero (pow_ne_zero m hy)), order_neg_of_inverse_valuation_ring_integral_closure, order_pow_valuation_ring_integral_closure]
      omega
  rw [integral_iff_valuation_subring_membership_valuation_order_and_truncation, ← key]
  refine ⟨fun H => ?_, fun H P hP h_y_exists_8 => ?_⟩
  · obtain ⟨P, hP⟩ := exists_valuation_subring j
    refine (hP _).1 (H P (fun a => (hP _).2 (order_of_algebra_map_is_zero j a).ge) ((hP _).2 ?_))
    rw [order_neg_of_inverse_valuation_ring_integral_closure]
    omega
  · by_cases hz : ∃ z ∈ P, (j z).order < 0
    · rw [div_eq_mul_inv, ← inv_pow]
      exact mul_mem (hf P hP hz) (pow_mem h_y_exists_8 m)
    · exact hp P hP (fun z element_in_b => not_lt.1 fun h => hz ⟨z, element_in_b, h⟩) _ H

theorem nonpositive_if_unbounded_near_zero {g : ℕ} (hg : transcendental_growth_condition k K g) (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
    (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P) {f : K} (hf : field_membership_via_valuation_subring j f) : (j f).order ≤ 0 := by
  by_contra h
  obtain ⟨a, rfl⟩ := valuation_subring_membership_implies_in_range hg (f := f) fun P hP => by
    by_cases hz : ∃ z ∈ P, (j z).order < 0
    · exact hf P hP hz
    · exact hp P hP (fun z element_in_b => not_lt.1 fun h => hz ⟨z, element_in_b, h⟩) _ (not_le.1 h).le
  exact h (order_of_algebra_map_is_zero j a).le

theorem integrally_closed_of_order_neg (hr : ∀ z, z ∈ valuation_adjoin_subalgebra j ↔ ∃ f, field_membership_via_valuation_subring j f ∧ j f = z) (hy : field_membership_via_valuation_subring j y)
    (h : (j y).order < 0) (hc : IsIntegrallyClosed (integralClosure (Algebra.adjoin k {y}) K)) :
    IsIntegrallyClosed (valuation_adjoin_subalgebra j) := by
  let e : integralClosure (Algebra.adjoin k {y}) K →+* valuation_adjoin_subalgebra j :=
    ((j : K →+* k⸨X⸩).comp (integralClosure (Algebra.adjoin k {y}) K).val.toRingHom).codRestrict (valuation_adjoin_subalgebra j)
      fun f => (hr _).2 ⟨f, (integral_iff_adjoin_integral hy h _).2 f.2, rfl⟩
  refine IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective e ⟨fun a b hab => ?_, fun z => ?_⟩)
  · exact Subtype.ext (j.injective (congrArg Subtype.val hab))
  · obtain ⟨f, hf, hz⟩ := (hr _).1 z.2
    exact ⟨⟨f, (integral_iff_adjoin_integral hy h _).1 hf⟩, Subtype.ext hz⟩

end bounded_height_framework.height_bound_conjectures_2.Field
