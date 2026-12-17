module
public import Proofs.valuation_wronskian_properties
public import Proofs.stalk_definedness_generic_point
public import Proofs.integral_norm_bound

@[expose] public section

namespace bounded_height_framework.distance_completeness

theorem product_formula_implies_support_finiteness : implication_single_c := by
  intro hL k _ _ V D l hl F _ _ _ P hP
  obtain ⟨U, f, s, t, hxU, hf, -, hb⟩ := hl P.pt
  obtain ⟨N, hN⟩ := implication_single_c.uniform_norm_bound_for_finite_family fun j => P.gen_element_of_index_schanuel_main_existence (t j)
  obtain ⟨N', hN'⟩ := hb N
  have hD : proper_integral_group_object_etale_derivations_galois_spectrum.regular_and_invertible P.pt (D.eqn P.pt) := not_not.1 hP
  have hu : proper_integral_group_object_etale_derivations_galois_spectrum.regular_and_invertible P.pt f := by
    simpa [div_mul_cancel₀ _ (D.divisor_eqn_nonzero P.pt)] using (hf P.pt hxU).mul hD
  have frame_derivative_formula : P.gen_element_of_index_schanuel_main_existence f ≠ 0 := P.evaluation_nonzero_iff_valuation.2 hu
  have nat_between_bounds : ((N' : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N'.ne_zero
  refine (((hL F).2.2.1 _ frame_derivative_formula).1.union ((hL F).2.2.1 _ nat_between_bounds).1).subset fun w hw => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  have hB : w.bound N' = 1 := by simp [valuation_subring_data_reduced_basis_valuation.bound, hc.2]
  have h := hN' F P w hxU hP fun j => hN w j
  rw [hB, Real.log_one, hc.1, Real.log_one, add_zero] at h
  exact hw (abs_nonpos_iff.1 h)

end bounded_height_framework.distance_completeness
