import Proofs.valuation_order_bounds
import Proofs.integral_level_set_membership

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem element_is_integral_over_adjoin (c : pair_with_step_bound) (h : order_gap_property g A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ f : K} {a b z : A} (ha : a ≠ 0) (hb : b ≠ 0) (hφ : φ * ι b = ι a)
    {m : ℕ} (hz : z ∈ Ideal.span {a, b} ^ m) (ho : m * min a.1.order b.1.order ≤ z.1.order)
    (hf : ι z = f * ι b ^ m) : IsIntegral (Algebra.adjoin k {φ}) f := by
  have n0 {x : A} (hx : x ≠ 0) : ι x ≠ 0 := fun e => hx (Subtype.ext (by rw [← hι, e, map_zero]; rfl))
  refine (integral_iff_valuation_subring_membership_valuation_order_and_truncation φ f).2 fun P hk hP => ?_
  by_cases hA : ∀ x, ι x ∈ P
  · let τ : A →+* P := (ι : A →+* K).codRestrict P hA
    have hI : (Ideal.span {a, b}).map τ ≤ Ideal.span {τ b} := by
      rw [Ideal.map_span, Set.image_pair, Ideal.span_le, Set.pair_subset_iff]
      exact ⟨Ideal.mem_span_singleton'.2 ⟨⟨φ, hP⟩, Subtype.ext hφ⟩, Ideal.mem_span_singleton_self _⟩
    have h1 := Ideal.pow_right_mono hI m (Ideal.map_pow τ _ m ▸ Ideal.mem_map_of_mem τ hz)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
    obtain ⟨y, hy⟩ := h1
    have hy : (y : K) * ι b ^ m = ι z := congrArg Subtype.val hy
    exact mul_right_cancel₀ (pow_ne_zero m (n0 hb)) (hy.trans hf) ▸ y.2
  · obtain ⟨x, hx⟩ := not_forall.1 hA
    have H := valuation_subring_membership_via_order c h hι hK P hk hx
    rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
    · exact zero_mem P
    have h1 := order_multiplicative_valuation_ring_integral_closure j (left_ne_zero_of_mul (hφ ▸ n0 ha)) (n0 hb)
    have h2 := order_multiplicative_valuation_ring_integral_closure j pair_zero_eq_encode_decode_state (pow_ne_zero m (n0 hb))
    rw [hφ, hι, hι] at h1
    rw [← hf, order_pow_valuation_ring_integral_closure, hι, hι] at h2
    rw [min_eq_right (by have := (H φ).1 hP; omega)] at ho
    exact (H f).2 (by omega)

theorem element_in_integral_closure_power (c : pair_with_step_bound) (h : order_gap_property g A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ f : K} {a b z : A} (ha : a ≠ 0) (hb : b ≠ 0) (hφ : φ * ι b = ι a)
    {m : ℕ} (hz : z ∈ Ideal.span {a, b} ^ m) (ho : m * min a.1.order b.1.order ≤ z.1.order)
    (hf : ι z = f * ι b ^ m) : f ∈ integral_submodule_height_bound_conjectures_3 k φ m := by
  have phi_is_nonzero : φ ≠ 0 := fun e => ha (Subtype.ext (by rw [← hι, ← hφ, e, zero_mul, map_zero]; rfl))
  refine (membership_integral_and_invertible_char φ m f).2 ⟨element_is_integral_over_adjoin c h hι hK ha hb hφ hz ho hf,
    element_is_integral_over_adjoin c h hι hK hb ha ?_ (Set.pair_comm a b ▸ hz) (min_comm a.1.order _ ▸ ho) ?_⟩
  · rw [← hφ, inv_mul_cancel_left₀ phi_is_nonzero]
  · rw [hf, ← hφ, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero m phi_is_nonzero)]

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
