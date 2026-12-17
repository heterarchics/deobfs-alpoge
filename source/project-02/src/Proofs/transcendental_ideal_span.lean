import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

private theorem transcendental_generator_spans_proper_ideal {k F : Type} [Field k] [Field F] [Algebra k F]
    {x : F} (hx : Transcendental k x) :
    Ideal.span {(⟨x, Algebra.subset_adjoin rfl⟩ : (Algebra.adjoin k {x}).toSubring)} ≠ ⊤ := by
  intro h
  rw [Ideal.span_singleton_eq_top] at h
  obtain ⟨⟨y, hy⟩, hxy⟩ := isUnit_iff_exists_inv.mp h
  have hy' : y ∈ Algebra.adjoin k {x} := hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨p, rfl⟩ := hy'
  have complex_sign_to_zmod2 : x * Polynomial.aeval x p = 1 := congrArg Subtype.val hxy
  have house_zero_eq_zero_house_function_and_theta_polynomials : Polynomial.aeval x (Polynomial.X * p - 1) = 0 := by
    simp [complex_sign_to_zmod2]
  have hp := (transcendental_iff.mp hx) _ house_zero_eq_zero_house_function_and_theta_polynomials
  have hc := congrArg (fun q => Polynomial.coeff q 0) hp
  simp at hc

theorem four_hypotheses_to_opaque_holds : four_hypotheses_to_nonconstant_positive_valuation := by
  intro _ h_intro_83 _ h_point k F _ _ _ _ x hx
  have pred_trace := (h_intro_83 k F x hx).1
  have hx0 : x ≠ 0 := by simpa using hx 0
  obtain ⟨V, mem_v_all, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _
    (transcendental_generator_spans_proper_ideal pred_trace)
  have hxV : x ∈ V.nonunits := hV ⟨_, Ideal.subset_span rfl, rfl⟩
  rw [ValuationSubring.mem_nonunits_iff] at hxV
  have vec_in_lifted_ideal : x ∈ V := (V.valuation_le_one_iff x).mp hxV.le
  have inv_in_set_2 : x⁻¹ ∉ V := by
    intro h
    have h1 := (V.valuation_le_one_iff x⁻¹).mpr h
    rw [map_inv₀] at h1
    have hpos : 0 < V.valuation x := by
      rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
      exact hx0
    exact absurd hxV (not_lt.mpr ((inv_le_one₀ hpos).mp h1))
  let P : valuation_subring_data_reduced_basis_valuation k F :=
    { R := V
      h_algebra_map_mem_3 := fun c => mem_v_all (Subalgebra.algebraMap_mem (Algebra.adjoin k {x}) c)
      ne_top := fun h => inv_in_set_2 (h ▸ ValuationSubring.mem_top _) }
  refine ⟨P, ?_⟩
  have add_order_eq_n : P.to_fin_conversion x = (P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series x : ℤ) := by
    simp only [valuation_subring_data_reduced_basis_valuation.to_fin_conversion]
    exact ite_eq_left_iff.mpr fun h => absurd vec_in_lifted_ideal h
  rw [add_order_eq_n, Nat.cast_pos, Nat.pos_iff_ne_zero]
  intro hn
  apply inv_in_set_2
  have independent_on_Z : P.upper_tail_sup 0 x⁻¹ := by
    right
    have : P.to_fin_conversion x⁻¹ = -(P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series x⁻¹⁻¹ : ℤ) := by
      simp only [valuation_subring_data_reduced_basis_valuation.to_fin_conversion]
      exact ite_eq_right_iff.mpr fun h => absurd h inv_in_set_2
    rw [this, inv_inv, hn]
    simp
  exact (h_point k F P x⁻¹).mpr independent_on_Z

end bounded_height_framework.reduced_basis_valuation
