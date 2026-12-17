import Proofs.modular_form_axioms

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter derivation_interpolation_data geometric_setup_field_extension_valuation

theorem log_quotient_bound_by_sum {E : Type} [Field E] (v : AbsoluteValue E ℝ) {R : Finset E} {a e : E} (h0 : 0 ∉ R) (h : a ≠ 0 ∧ e ∈ R) :
    Real.log (v (a / e)) ≤ Real.log (v a) + ∑ x ∈ R, Real.posLog (v x⁻¹) := by
  rw [div_eq_mul_inv, map_mul, Real.log_mul (v.ne_zero h.1) (v.ne_zero (inv_ne_zero (ne_of_mem_of_not_mem h.2 h0)))]
  exact add_le_add le_rfl ((le_max_right 0 _).trans
    (Finset.single_le_sum (f := fun x => Real.posLog (v x⁻¹)) (fun _ _ => Real.posLog_nonneg) h.2))

theorem modular_form_to_determinant_norm_implication : axioms_imply_matrix_determinant_norm_bound := by
  intro _ E _ _ R α e α' e' h0 h h' hfin
  obtain ⟨T, hT⟩ : ∃ T : Finset (FinitePlace E), ∀ v ∉ T, ∀ x ∈ Set.range α' ∪ R, v x = 1 := by
    refine ⟨((hfin.union R.finite_toSet).biUnion fun x hx => FinitePlace.hasFiniteMulSupport (x := x) ?_).toFinset,
      fun v frame_derivative_formula x hx => by_contra fun hn => frame_derivative_formula ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hx hn))⟩
    rcases hx with ⟨v, rfl⟩ | hx
    exacts [(h' v).1, ne_of_mem_of_not_mem hx h0]
  have hs : ∀ f : FinitePlace E → ℝ, (∀ v ∉ T, f v = 0) → ∑ᶠ v, f v = ∑ v ∈ T, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v frame_derivative_formula => by_contra fun hn => frame_derivative_formula (hf v hn)
  have h1 : ∀ x ∈ R, logHeight₁ x =
      ∑ v : InfinitePlace E, v.mult * Real.posLog (v x⁻¹) + ∑ v ∈ T, Real.posLog (v x⁻¹) := fun x hx => by
    rw [← logHeight₁_inv, NumberField.logHeight₁_eq, hs _ fun v frame_derivative_formula => by simp [hT v frame_derivative_formula x (Or.inr hx)]]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, add_add_add_comm,
    hs _ fun v frame_derivative_formula => by simp [hT v frame_derivative_formula _ (Or.inl ⟨v, rfl⟩), hT v frame_derivative_formula _ (Or.inr (h' v).2)],
    hs _ fun v frame_derivative_formula => by simp [hT v frame_derivative_formula _ (Or.inl ⟨v, rfl⟩)], Finset.sum_comm, Finset.sum_comm (s := R),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun v _ => ?_) (Finset.sum_le_sum fun v _ => log_quotient_bound_by_sum v.1 h0 (h' v))
  rw [← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (log_quotient_bound_by_sum v.1 h0 (h v)) (Nat.cast_nonneg _)

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
