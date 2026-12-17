import Proofs.eventually_finrank_formula
import Proofs.transcendental_adjoin_dimension

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle
open differential_operator_structure (order_gap_property)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ} {A : Subalgebra k k⸨X⸩}
  {j : K →ₐ[k] k⸨X⸩} {ι : A →ₐ[k] K}

theorem integral_element_iff_in_ring (c : pair_with_step_bound) (h : order_gap_property g A) (hn : IsIntegrallyClosed A) (hι : ∀ a, j (ι a) = a)
    (hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a) (f : K) : field_membership_via_valuation_subring j f ↔ f ∈ ι.range := by
  have inj : Function.Injective ι := fun a b e => Subtype.ext (by rw [← hι, ← hι, e])
  have := dedekind_domain_from_hypothesis c h hn
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨y, -, hy⟩ := order_witnessed_in_subalgebra c h (e := 2 * g + 1) (by omega)
    obtain ⟨z, -, hz⟩ := local_membership_implies_global_membership (ι := ι) (I := ⊤) (y := f) fun p hp => by
      obtain ⟨P, hP⟩ := dedekind_prime_ideal_has_valuation_subring hK inj p
      have hA : ∀ a, ι a ∈ P := fun a => (hP _).2 ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, a, by simp⟩
      obtain ⟨x, hx, z, hz⟩ := (hP f).1 (hf P (fun a => ι.commutes a ▸ hA _) ⟨ι y, hA y, by rw [hι, hy]; omega⟩)
      exact ⟨x, hx, z, trivial, hz⟩
    exact ⟨z, hz⟩
  · rintro ⟨a, rfl⟩ P hk ⟨y, hy, ho⟩
    by_contra ha
    exact ho.not_ge ((valuation_subring_membership_via_order c h hι hK P hk ha y).1 hy)

theorem field_props_implies_prop_g : full_chain_implies_construction := by
  intro c _ _ s i k K _ _ _ _ g j A h hn ⟨hA, hj⟩
  let ι : A →ₐ[k] K := ((AlgEquiv.ofInjectiveField j).symm : j.range →ₐ[k] K).comp (Subalgebra.inclusion hA)
  have hι : ∀ a, j (ι a) = a := fun a =>
    congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (Subalgebra.inclusion hA a))
  have h0 : ∀ a ≠ 0, ι a ≠ 0 := fun a a0 e => a0 (Subtype.ext (by rw [← hι, e, map_zero]; rfl))
  have hK : ∀ f, ∃ a b : A, b ≠ 0 ∧ f * ι b = ι a := fun f => by
    obtain ⟨b, hb, index_three, ha⟩ := hj f
    exact ⟨⟨_, ha⟩, ⟨b, hb⟩, fun e => index_three (congrArg Subtype.val e), j.injective (by simp [hι, mul_comm])⟩
  obtain ⟨x, x0, hx⟩ := order_witnessed_in_subalgebra c h (e := 2 * g) le_rfl
  obtain ⟨y, residual_vector, hy⟩ := order_witnessed_in_subalgebra c h (e := 2 * g + 1) (by omega)
  refine ⟨⟨⟨ι y, ?_⟩, fun φ hφ => ?_⟩, ⟨ι x * (ι y)⁻¹, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩
    have := order_of_algebra_map_is_zero j a
    rw [ha, hι, hy] at this
    omega
  · have ht := transcendental_from_nonrange j hφ
    have := finite_dim_transfer_via_transcendental c h hι hK ht
    exact ⟨ht, this, eventually_finrank_formula c s i h hn hι hK ht⟩
  · rw [order_multiplicative_valuation_ring_integral_closure j (h0 x x0) (inv_ne_zero (h0 y residual_vector)), order_neg_of_inverse_valuation_ring_integral_closure, hι, hι, hx, hy]
    omega
  · refine (congrArg (Algebra.adjoin k) (Set.ext fun z => ⟨?_, fun hz => ?_⟩)).trans (Algebra.adjoin_eq A)
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨a, rfl⟩ := (integral_element_iff_in_ring c h hn hι hK f).1 hf
      exact (hι a).symm ▸ a.2
    · exact ⟨ι ⟨z, hz⟩, (integral_element_iff_in_ring c h hn hι hK _).2 ⟨_, rfl⟩, hι _⟩

end bounded_height_framework.height_bound_conjectures_2.Field.herbrand_dimension_formula_2
