import Proofs.constrained_solution_lattice
import Proofs.valuation_scaling_properties
import Proofs.valuation_lattice_reduction_2

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula

open Module lattice_reduction_core
open scoped Classical NNReal

theorem main_result_195 : graded_trace_bound_from_lattice_axioms := by
  intro cl k F _ _ _ _ E Z γ c hγ hd
  have reg : ∀ P ∈ Z, ∀ q : bounded_element_submodule k E, P.upper_tail_sup 0 (q.1 * γ P) := fun P h q => by
    simpa using P.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio ((cl.valuation_ring_membership _ _ _ _).1 q.2 P) (Or.inr (hγ P h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : bounded_element_submodule k E →ₗ[k] Z → k, ∀ q P, Φ q P = P.1.val (q * γ P) := ⟨
    { toFun := fun q P => P.1.val (q * γ P)
      map_add' := fun q q' => funext fun P => by
        simpa [add_mul] using P.1.val_add_height_bound_valuation_framework cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation cl.trivial_on_base cl.val_residue_approx (reg P P.2 q) (reg P P.2 q')
      map_smul' := fun a q => funext fun P => by simpa using P.1.smul_fst_commutes cl a (reg P P.2 q) }, fun _ _ => rfl⟩
  have dg : divisor_data.degree_2 (E - ∑ x ∈ Z, Finsupp.single x 1) = E.degree_2 - Z.card := by
    rw [divisor_data.degree_sub, divisor_data.degree_2.eq_1 (∑ x ∈ Z, _), Finsupp.sum_finsetSum_index (by simp) (by simp) |>.symm]
    simp
  have := cl.h_finite_dim_7 k F E
  have := cl.h_finite_dim_7 k F (E - ∑ x ∈ Z, Finsupp.single x 1)
  have e1 := Φ.finrank_range_add_finrank_ker
  have e2 := Submodule.finrank_mono (show (LinearMap.ker Φ).map (bounded_element_submodule k E).subtype ≤
      bounded_element_submodule k (E - ∑ x ∈ Z, Finsupp.single x 1) by
    rintro _ ⟨q, hq, rfl⟩
    refine (cl.valuation_ring_membership _ _ _ _).2 fun P => ?_
    rw [Finsupp.sub_apply, evaluation_of_finite_sum_of_singles]
    split_ifs with h
    · refine (eq_or_ne q.1 0).imp_right fun q0 => ?_
      have := (P.val_eq_zero_iff_nonunit cl (reg P h q)).1 ((hΦ q ⟨P, h⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
      rw [P.iff_le_valuation (mul_ne_zero q0 (hγ P h).1), cl.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ q0 (hγ P h).1, (hγ P h).2] at this
      change _ ≤ P.to_fin_conversion q.1
      omega
    · simpa using (cl.valuation_ring_membership _ _ _ _).1 q.2 P)
  rw [Submodule.finrank_map_subtype_eq] at e2
  have eval_one_neg_three_sum_twelve := cl.finrank_degree k F E (by omega)
  have eval_one_plus_three_sum_twelve := cl.finrank_degree k F (E - ∑ x ∈ Z, Finsupp.single x 1) (by omega)
  have eval_zero_neg_poly_eq_t_minus_three_sq := (LinearMap.range Φ).finrank_le
  obtain ⟨q, hq⟩ := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range Φ) (by
    rw [finrank_pi, Fintype.card_coe] at eval_zero_neg_poly_eq_t_minus_three_sq ⊢
    omega)) fun P => c P
  exact ⟨q, q.2, fun P h => (hΦ q ⟨P, h⟩).symm.trans (congrFun hq _)⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_dimension_formula
