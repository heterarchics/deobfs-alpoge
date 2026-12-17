import Proofs.herbrand_dimension_formula
import Proofs.dedekind_comaximal_pole

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem dedekind_domain_from_hypothesis (c : pair_with_step_bound) (h : order_gap_property g A) (hn : IsIntegrallyClosed A) : IsDedekindDomain A := by
  obtain ⟨C, hC, -, e⟩ := (c.height_with_iff.h_order_valuation k g A).1 h.1 h.2
  have : IsNoetherianRing A := isNoetherianRing_of_fg (e ▸ (c.height_with_iff.ring_span_char k g C hC).2.2.2.1 ▸
    Subalgebra.fg_def.2 ⟨_, (Set.finite_Iic _).image _, rfl⟩)
  have : Ring.DimensionLEOne A := ⟨fun {p} h0 _ => by
    have := @Algebra.IsIntegral.of_finite k _ _ _ _ (quotient_finite_dimensional c h h0)
    exact Ideal.Quotient.maximal_of_isField p (isField_of_isIntegral_of_isField' (Field.toIsField k))⟩
  exact {}

theorem dedekind_prime_ideal_has_valuation_subring [IsDedekindDomain A] (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) (hι : Function.Injective ι)
    (p : Ideal A) [p.IsPrime] : ∃ P : ValuationSubring K, ∀ y, y ∈ P ↔ ∃ x ∉ p, ∃ z, y * ι x = ι z := by
  have hp := ‹p.IsPrime›
  have h1 := (Ideal.ne_top_iff_one p).1 hp.ne_top
  refine ⟨{ carrier := {y | ∃ x ∉ p, ∃ z, y * ι x = ι z}
            one_mem' := ⟨1, h1, 1, one_mul _⟩
            zero_mem' := ⟨1, h1, 0, by simp⟩
            mul_mem' := fun ⟨x, hx, z, e⟩ ⟨x', hx', z', e'⟩ => ⟨x * x', hp.mul_notMem hx hx', z * z', by
              rw [map_mul, map_mul, ← e, ← e']; ring⟩
            add_mem' := fun ⟨x, hx, z, e⟩ ⟨x', hx', z', e'⟩ => ⟨x * x', hp.mul_notMem hx hx', z * x' + z' * x, by
              simp only [map_mul, map_add, ← e, ← e']; ring⟩
            neg_mem' := fun ⟨x, hx, z, e⟩ => ⟨x, hx, -z, by rw [map_neg, ← e, neg_mul]⟩
            mem_or_inv_mem' := fun y => ?_ }, fun _ => Iff.rfl⟩
  obtain ⟨a, b, hb, e⟩ := hK y
  obtain ⟨u, ⟨s, hs⟩, w, hw⟩ := dedekind_comaximal_decomposition a b
  have index_three := (map_ne_zero_iff ι hι).2 hb
  replace hs := congrArg ι hs
  replace hw := congrArg ι hw
  rw [map_mul, map_mul, ← e] at hs hw
  by_cases hu : u ∈ p
  · rcases eq_or_ne y 0 with rfl | residual_vector
    · exact .inl ⟨1, h1, 0, by simp⟩
    exact .inr ⟨1 - u, fun h => h1 (by simpa using add_mem h hu), w, (inv_mul_eq_iff_eq_mul₀ residual_vector).2
      (mul_left_cancel₀ index_three (by linear_combination hw))⟩
  · exact .inl ⟨u, hu, s, mul_left_cancel₀ index_three (by linear_combination hs)⟩

theorem local_membership_implies_global_membership {I : Ideal A} {y : K}
    (h : ∀ p : Ideal A, p.IsMaximal → ∃ x ∉ p, ∃ z ∈ I, y * ι x = ι z) : ∃ z ∈ I, ι z = y := by
  let J : Ideal A :=
    { carrier := {x | ∃ z ∈ I, y * ι x = ι z}
      zero_mem' := ⟨0, I.zero_mem, by simp⟩
      add_mem' := fun ⟨z, hz, e⟩ ⟨z', hz', e'⟩ => ⟨z + z', add_mem hz hz', by rw [map_add, map_add, mul_add, e, e']⟩
      smul_mem' := fun r _ ⟨z, hz, e⟩ => ⟨r * z, I.mul_mem_left r hz, by
        rw [smul_eq_mul, map_mul, map_mul, ← e, mul_left_comm]⟩ }
  obtain ⟨z, hz, e⟩ : 1 ∈ J := (Ideal.eq_top_iff_one J).1 (by
    by_contra left_kernel_of_one_minus_eps
    obtain ⟨p, hp, le⟩ := J.exists_le_maximal left_kernel_of_one_minus_eps
    obtain ⟨x, hx, hx'⟩ := h p hp
    exact hx (le hx'))
  exact ⟨z, hz, by rw [← e, map_one, mul_one]⟩

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
