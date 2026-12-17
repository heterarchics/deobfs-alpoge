import Proofs.dedekind_domain_valuation
import Proofs.valuation_ring_integral_order
import Proofs.integral_level_set_membership

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem dedekind_ideal_order_bound [IsDedekindDomain A] (h : order_gap_property g A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) {φ f : K} {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hφ : φ * ι b = ι a) {m : ℕ}
    (hf : f ∈ integral_submodule_height_bound_conjectures_3 k φ m) :
    ∃ z ∈ Ideal.span {a, b} ^ m, m * min a.1.order b.1.order ≤ z.1.order ∧ ι z = f * ι b ^ m := by
  have inj : Function.Injective ι := fun x y e => Subtype.ext (by rw [← hι, e, hι])
  have ne {x : A} (hx : x ≠ 0) : ι x ≠ 0 := (map_ne_zero_iff ι inj).2 hx
  have phi_is_nonzero : φ ≠ 0 := fun e => ne ha (by rw [← hφ, e, zero_mul])
  obtain ⟨h1, h2⟩ := (membership_integral_and_invertible_char φ m f).1 hf
  have key (P : ValuationSubring K) (hP : ∀ x, algebraMap k K x ∈ P) :
      ∃ c ∈ ({a, b} : Set A), ∃ y ∈ P, f * ι b ^ m = y * ι c ^ m := by
    rcases P.mem_or_inv_mem φ with e | e
    · exact ⟨b, by simp, f, (integral_iff_valuation_subring_membership_valuation_order_and_truncation φ f).1 h1 P hP e, rfl⟩
    · exact ⟨a, by simp, _, (integral_iff_valuation_subring_membership_valuation_order_and_truncation _ _).1 h2 P hP e, by rw [← hφ, mul_pow]; field_simp⟩
  obtain ⟨z, hz, e⟩ := local_membership_implies_global_membership (ι := ι) (I := Ideal.span {a, b} ^ m) (y := f * ι b ^ m) fun p hp => by
    obtain ⟨P, hP⟩ := dedekind_prime_ideal_has_valuation_subring hK inj p
    obtain ⟨c, hc, y, hy, e⟩ := key P fun x => (hP _).2
      ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, algebraMap k A x, by rw [map_one, mul_one, ι.commutes]⟩
    obtain ⟨x, hx, z, hz⟩ := (hP y).1 hy
    exact ⟨x, hx, z * c ^ m, Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.subset_span hc) m),
      by rw [e, map_mul, map_pow, ← hz, mul_right_comm]⟩
  refine ⟨z, hz, ?_, e⟩
  obtain ⟨P, hP⟩ := exists_valuation_subring j
  obtain ⟨c, hc, y, hy, e'⟩ := key P fun x => (hP _).2 (order_of_algebra_map_is_zero j x).ge
  have hm : min a.1.order b.1.order ≤ c.1.order ∧ c ≠ 0 := by
    rcases hc with rfl | rfl
    exacts [⟨min_le_left _ _, ha⟩, ⟨min_le_right _ _, hb⟩]
  have hm' := mul_le_mul_of_nonneg_left hm.1 (Nat.cast_nonneg (α := ℤ) m)
  rw [← hι z, e, e']
  obtain rfl | residual_vector := eq_or_ne y 0
  · simpa using hm'.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (h.1 _ c.2))
  · rw [order_multiplicative_valuation_ring_integral_closure j residual_vector (pow_ne_zero m (ne hm.2)), order_pow_valuation_ring_integral_closure, hι]
    exact le_add_of_nonneg_of_le ((hP y).1 hy) hm'

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
