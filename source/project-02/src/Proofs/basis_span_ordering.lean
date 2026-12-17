import Proofs.bounded_submodule_norm
import Proofs.quadratic_form_valuation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ordering_equivalence_main_result

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {ρ : ℕ}

theorem repr_zero_outside_span (e : Basis (Fin ρ) K W) {i j : Fin ρ} {z : W}
    (hz : z ∈ Submodule.span K (e '' {k | k < i})) (hj : i ≤ j) : e.repr z j = 0 := by
  rw [e.mem_span_image] at hz
  by_contra h
  exact absurd (hz (Finsupp.mem_support_iff.mpr h)) (not_lt.mpr hj)

theorem lead_condition_iff (e : Basis (Fin ρ) K W) (S : Set W) (i : Fin ρ) (a : K) :
    (∃ z ∈ Submodule.span K (e '' {k | k < i}), a • e i + z ∈ S) ↔
      ∃ w ∈ S, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = a := by
  constructor
  · rintro ⟨z, hz, hw⟩
    refine ⟨_, hw, fun j hj => ?_, ?_⟩
    · simp [repr_zero_outside_span e hz hj.le, hj.ne]
    · simp [repr_zero_outside_span e hz le_rfl]
  · rintro ⟨w, hw, bound_monotone_exponent, hi⟩
    refine ⟨w - a • e i, ?_, by simpa using hw⟩
    rw [e.mem_span_image]
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
    simp only [Set.mem_ofPred_eq]
    by_contra hji
    rcases (not_lt.mp hji).lt_or_eq with h | h
    · exact hj (by simp [bound_monotone_exponent j h, h.ne])
    · subst h
      exact hj (by simp [hi])

end ordering_equivalence_main_result

theorem ordering_equivalence_main_result : ordering_equivalence_prop := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ ρ G e o M h_last_hypothesis_6
  have := hx.closed
  have hA : ∀ i : Fin ρ, {j | monomial_order_lt_single o j i} = {j | j < i} := fun i => Set.ext fun j => h_last_hypothesis_6 j i
  have key : ∀ (V : ValuationSubring K) i a,
      (∃ z ∈ Submodule.span K (e '' {j | monomial_order_lt_single o j i}), a • e i + z ∈ mem_3 V 1 (G : Set W)) ↔
        monic_of_neg_degree G e V i a := by
    intro V i a
    rw [hA i]
    refine (ordering_equivalence_main_result.lead_condition_iff e (mem_3 V 1 (G : Set W)) i a).trans ?_
    simp only [monic_of_neg_degree, integral_closure_eq_unit_valuation, SetLike.mem_coe]
  have h_not_in_span : ∀ i, e i ∉ Submodule.span K (e '' {j | monomial_order_lt_single o j i}) := by
    intro i h
    rw [hA i, e.mem_span_image, e.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero] at h
    exact lt_irrefl i (h (Finset.mem_singleton_self i))
  have chain_equiv_iff : chain_of_boxes L Ω o G e M ↔
      ∀ V, Over L Ω V → ∀ i a, monic_of_neg_degree G e V i a ↔ V.valuation a ≤ weight_function_sieve_bilinear_intersection_axioms (M i) V := by
    constructor
    · intro h V hV i a
      rw [← key]
      exact (h i).2 V hV a
    · intro h i
      exact ⟨h_not_in_span i, fun V hV a => (key V i a).trans (h V hV i a)⟩
  refine ⟨?_, fun h => ?_⟩
  · rw [chain_equiv_iff]
    constructor
    · rintro ⟨hab, hle⟩ V hV i a
      obtain ⟨u, hu⟩ := divisor_equiv_exists (M i) V
      have hu0 := divisor_equiv_nonzero hu
      have frame_derivative_formula := divisor_equiv_iff_valuation_eq.mp hu
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr hu0
      constructor
      · intro ha
        have h1 := (V.valuation_le_one_iff _).mpr (hle V hV i u a hu ha)
        calc V.valuation a = V.valuation (a / u) * V.valuation u := by
              rw [← map_mul, div_mul_cancel₀ a hu0]
          _ ≤ 1 * V.valuation u := mul_le_mul_left h1 _
          _ = weight_function_sieve_bilinear_intersection_axioms (M i) V := by rw [one_mul, frame_derivative_formula]
      · intro ha
        rw [← frame_derivative_formula] at ha
        have h1 : V.valuation (a / u) ≤ 1 := by
          rw [map_div₀, div_eq_mul_inv]
          calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left ha _
            _ = 1 := mul_inv_cancel₀ hvu
        obtain ⟨w, hw, bound_monotone_exponent, hi⟩ := hab V hV i u hu
        refine ⟨(a / u) • w, integral_closure_eq_unit_valuation.mpr (submodule_smul_mem_iff _ (by simpa using h1) (integral_closure_eq_unit_valuation.mp hw)),
          fun j hj => by simp [bound_monotone_exponent j hj], ?_⟩
        simp [hi, div_mul_cancel₀ a hu0]
    · intro h
      refine ⟨fun V hV i u hu => (h V hV i u).mpr (divisor_equiv_iff_valuation_eq.mp hu).le,
        fun V hV i u u' hu hu' => ?_⟩
      have h1 := (h V hV i u').mp hu'
      rw [← divisor_equiv_iff_valuation_eq.mp hu] at h1
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr (divisor_equiv_nonzero hu)
      rw [← V.valuation_le_one_iff, map_div₀, div_eq_mul_inv]
      calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left h1 _
        _ = 1 := mul_inv_cancel₀ hvu
  · have cubic_diophantine_bound_for_helper_fn : ∀ i, e i ∈ Submodule.span K (G : Set W) := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        obtain ⟨u, hu0, hu⟩ := divisor_valuation_exists_nonzero (M i) (⊤ : ValuationSubring K)
        obtain ⟨z, hz, hw⟩ := ((h i).2 ⊤ over_top_valuation_subring u).mpr hu.le
        have witness_exists_4 : z ∈ Submodule.span K (G : Set W) := by
          refine Submodule.span_le.mpr ?_ hz
          rintro _ ⟨j, hj, rfl⟩
          exact ih j ((h_last_hypothesis_6 j i).mp hj)
        have h2 : u • e i ∈ Submodule.span K (G : Set W) := by
          simpa using Submodule.sub_mem _ (basis_image_in_span hw) witness_exists_4
        exact (Submodule.smul_mem_iff _ hu0).mp h2
    rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact cubic_diophantine_bound_for_helper_fn i

end bounded_height_framework.scheme_height_bounds.integral_element_structure
